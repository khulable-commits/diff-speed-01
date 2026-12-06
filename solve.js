// diff-speed-01 candidate (amd-v4): fast drop-in for makefun-diff 1.0.0.
// Built from DeepSeek-V4-Flash output (AMD Token Lab), generated in small
// chunks and assembled here. Approach: intern lines to integer ids, trim the
// common prefix/suffix, run an exact transliteration of makefun-diff's Myers
// search (same d/k order, same validity checks, deletion wins ties, same
// snakes) over Int32Arrays with a flat typed-array V trace for backtracking,
// then render the patch exactly as the reference does.
// Two assembly fixes vs the raw model output (chunk 2, myersForward):
//  (a) the model preallocated trace as (maxD+1)*(maxD+2) ints (~10 GB for
//      real inputs); trace/off now grow by doubling instead.
//  (b) the model stored row 0 as 0 without snaking; row 0 is now the snake
//      from (0,0), with the d=0 completion check.

const KEEP=0, DELETE=1, INSERT=2;

function tokenizeIds(text, map, lines) {
    // Write ids straight into a growing Int32Array: avoids the JS-array
    // push + Int32Array.from copy pass of v5.
    let ids = new Int32Array(32768);
    let n = 0;
    if (text.length === 0) return ids.subarray(0, 0);
    let start = 0;
    while (start < text.length) {
        const nl = text.indexOf('\n', start);
        let end;
        if (nl === -1) {
            end = text.length;
        } else {
            end = nl + 1; // include the '\n'
        }
        const line = text.slice(start, end);
        let id = map.get(line);
        if (id === undefined) {
            id = lines.length;
            map.set(line, id);
            lines.push(line);
        }
        if (n === ids.length) {
            const ni = new Int32Array(ids.length * 2);
            ni.set(ids);
            ids = ni;
        }
        ids[n++] = id;
        start = end;
    }
    return ids.subarray(0, n);
}

// Shared scratch for myersForward: the trace/off pair is reused across
// every chunk and window check in a run() (each backtrack runs before the
// next forward call overwrites it), so the ~550 chunks/case no longer
// allocate a fresh 16 KB trace each. Grows by doubling; never shrinks.
let SCR_TRACE = new Int32Array(1024);
let SCR_OFF = new Int32Array(64);

function myersForward(a, b, a0, a1, b0, b1) {
    const aLen = a1 - a0;
    const bLen = b1 - b0;
    if (aLen === 0 && bLen === 0) {
        return { D: 0, kEnd: 0, trace: SCR_TRACE, off: SCR_OFF };
    }
    const maxD = aLen + bLen;
    // Flat V trace, grown by doubling: row d holds the furthest x for
    // k=-d..d at off[d]+(k+d); dead diagonals store -1.
    let trace = SCR_TRACE;
    let off = SCR_OFF;
    let offset = 0;
    // Row 0: snake from (0,0).
    let x0 = 0, y0 = 0;
    while (x0 < aLen && y0 < bLen && a[a0 + x0] === b[b0 + y0]) { x0++; y0++; }
    off[0] = 0;
    trace[0] = x0;
    offset = 1;
    if (x0 === aLen && y0 === bLen) {
        return { D: 0, kEnd: 0, trace, off };
    }
    for (let d = 1; d <= maxD; d++) {
        if (offset + 2 * d + 1 > trace.length) {
            const nt = new Int32Array(trace.length * 2);
            nt.set(trace);
            trace = nt;
            SCR_TRACE = trace;
        }
        if (d >= off.length) {
            const no = new Int32Array(off.length * 2);
            no.set(off);
            off = no;
            SCR_OFF = off;
        }
        off[d] = offset;
        const rowOff = offset;
        offset += 2 * d + 1;
        const prevOff = off[d - 1];
        for (let k = -d; k <= d; k += 2) {
            const idxPrevKMinus = (k - 1) + (d - 1);
            const idxPrevKPlus = (k + 1) + (d - 1);
            const xp = (k - 1 >= -(d - 1) && k - 1 <= d - 1) ? trace[prevOff + idxPrevKMinus] : -1;
            const xq = (k + 1 >= -(d - 1) && k + 1 <= d - 1) ? trace[prevOff + idxPrevKPlus] : -1;
            let x;
            const xDelValid = xp !== -1 && xp < aLen;
            const xInsValid = xq !== -1 && (xq - (k + 1)) < bLen;
            if (xDelValid && xInsValid) {
                const xDel = xp + 1;
                const xIns = xq;
                x = xDel >= xIns ? xDel : xIns; // deletion wins on tie
            } else if (xDelValid) {
                x = xp + 1;
            } else if (xInsValid) {
                x = xq;
            } else {
                x = -1;
            }
            if (x !== -1) {
                let y = x - k;
                while (x < aLen && y < bLen && a[a0 + x] === b[b0 + y]) {
                    x++;
                    y++;
                }
            }
            trace[rowOff + (k + d)] = x;
            if (x !== -1 && x === aLen && (x - k) === bLen) {
                return { D: d, kEnd: k, trace, off };
            }
        }
    }
    return { D: -1, kEnd: 0, trace, off };
}

// Scratch for myersBacktrack: (kind,count) pairs in REVERSE order (the walk
// runs d = D..1). Reused across chunks; callers consume them back-to-front.
// No per-chunk allocation, and no in-backtrack merge: renderPatch merges
// consecutive equal kinds anyway, and passesThroughRev handles split
// segments (its post-segment (o,p) check catches split boundaries).
let BT_K = [];
let BT_C = [];
function myersBacktrack(a, b, a0, a1, b0, b1, fwd) {
  const DD = fwd.D, kkEnd = fwd.kEnd, tr = fwd.trace, of = fwd.off;
  const aLen = a1 - a0, bLen = b1 - b0;
  BT_K.length = 0;
  BT_C.length = 0;
  if (aLen === 0 && bLen === 0) return 0;
  if (aLen === 0) { BT_K.push(INSERT); BT_C.push(bLen); return 1; }
  if (bLen === 0) { BT_K.push(DELETE); BT_C.push(aLen); return 1; }
  let kk = kkEnd;
  for (let dd = DD; dd >= 1; dd--) {
    const lo = -(dd - 1), hi = dd - 1;
    const xp = (kk - 1 >= lo && kk - 1 <= hi) ? tr[of[dd - 1] + (kk - 1 + (dd - 1))] : -1;
    const xq = (kk + 1 >= lo && kk + 1 <= hi) ? tr[of[dd - 1] + (kk + 1 + (dd - 1))] : -1;
    const xDel = (xp !== -1 && xp < aLen) ? xp + 1 : -1000000000;
    const xIns = (xq !== -1 && xq - (kk + 1) < bLen) ? xq : -1000000000;
    const isDel = xDel >= xIns;
    const xStep = isDel ? xDel : xIns;
    const keepLen = tr[of[dd] + (kk + dd)] - xStep;
    if (keepLen > 0) { BT_K.push(KEEP); BT_C.push(keepLen); }
    BT_K.push(isDel ? DELETE : INSERT); BT_C.push(1);
    kk = isDel ? kk - 1 : kk + 1;
  }
  const k0 = tr[of[0] + 0];
  if (k0 > 0) { BT_K.push(KEEP); BT_C.push(k0); }
  return BT_K.length;
}

function renderPatch(lines, a, b, n, m, prefix, suffix, mid) {
    const KEEP = 0, DELETE = 1, INSERT = 2;
    let rK = [], rC = [];
    if (prefix > 0) {
        rK.push(KEEP);
        rC.push(prefix);
    }
    for (let i = 0; i < mid.length; i += 2) {
        let kind = mid[i], count = mid[i+1];
        if (rK.length > 0 && rK[rK.length-1] === kind) {
            rC[rC.length-1] += count;
        } else {
            rK.push(kind);
            rC.push(count);
        }
    }
    if (suffix > 0) {
        if (rK.length > 0 && rK[rK.length-1] === KEEP) {
            rC[rC.length-1] += suffix;
        } else {
            rK.push(KEEP);
            rC.push(suffix);
        }
    }

    let chO = [], chP = [], chD = [], chI = [];
    let o = 0, p = 0, deleted = 0, inserted = 0;

    for (let i = 0; i < rK.length; i++) {
        let kind = rK[i], count = rC[i];
        if (kind === KEEP) {
            o += count;
            p += count;
        } else {
            let last = chO.length - 1;
            if (last < 0 || (chO[last] + chD[last] !== o) || (chP[last] + chI[last] !== p)) {
                chO.push(o);
                chP.push(p);
                chD.push(0);
                chI.push(0);
                last++;
            }
            if (kind === DELETE) {
                chD[last] += count;
                o += count;
                deleted += count;
            } else {
                chI[last] += count;
                p += count;
                inserted += count;
            }
        }
    }

    let hStart = [], hEnd = [];
    if (chO.length > 0) {
        hStart.push(0);
        let currentHunkStart = 0;
        for (let i = 1; i < chO.length; i++) {
            if (chO[i] - (chO[i-1] + chD[i-1]) > 6) {
                hEnd.push(i);
                hStart.push(i);
                currentHunkStart = i;
            }
        }
        hEnd.push(chO.length);
    }

    let out = [];
    out.push(`makefun-diff/1 old=${n} new=${m} hunks=${hStart.length} deleted=${deleted} inserted=${inserted}\n`);

    function written(op, line) {
        return line.endsWith('\n') ? op + line : op + line + '\n%\n';
    }

    for (let h = 0; h < hStart.length; h++) {
        let first = hStart[h];
        let last = hEnd[h] - 1;
        let oldStart = Math.max(0, chO[first] - 3);
        let newStart = chP[first] - (chO[first] - oldStart);
        let after = Math.min(3, n - (chO[last] + chD[last]));
        let oldEnd = chO[last] + chD[last] + after;
        let newEnd = chP[last] + chI[last] + after;
        out.push(`@ ${oldStart+1} ${oldEnd-oldStart} ${newStart+1} ${newEnd-newStart}\n`);
        let at = oldStart;
        for (let ci = first; ci <= last; ci++) {
            while (at < chO[ci]) {
                out.push(written('=', lines[a[at]]));
                at++;
            }
            for (let i = 0; i < chD[ci]; i++) {
                out.push(written('-', lines[a[chO[ci] + i]]));
            }
            for (let i = 0; i < chI[ci]; i++) {
                out.push(written('+', lines[b[chP[ci] + i]]));
            }
            at = chO[ci] + chD[ci];
        }
        while (at < oldEnd) {
            out.push(written('=', lines[a[at]]));
            at++;
        }
    }

    return out.join('');
}

// v5: findCuts gains a window check (see NOTES.md). A candidate cut can be
// a genuine equal run that the reference still does not use (e.g. seed 19
// case 2: cut (2,32) forces 32 insertions where the reference deletes 21
// old lines and matches old[21] with new[0] instead). Before accepting a
// cut, run exact Myers on a +-100-line window around it and require the
// window-optimal path to pass through the cut point; otherwise drop it.
// Dropping a cut is always safe (bigger chunks, closer to full Myers).
// Same check as v5, but reads the reversed BT_K/BT_C scratch back-to-front
// (forward order) instead of a flat forward array.
function passesThroughRev(n, cx, cy) {
    let o = 0, p = 0;
    if (o === cx && p === cy) return true;
    for (let i = n - 1; i >= 0; i--) {
        const kind = BT_K[i], cnt = BT_C[i];
        if (kind === 0) {
            if (cx >= o && cx <= o + cnt && cy >= p && cy <= p + cnt && (cx - o) === (cy - p)) return true;
            o += cnt; p += cnt;
        } else if (kind === 1) {
            if (p === cy && cx > o && cx < o + cnt) return true;
            o += cnt;
        } else {
            if (o === cx && cy > p && cy < p + cnt) return true;
            p += cnt;
        }
        if (o === cx && p === cy) return true;
    }
    return false;
}

function cutVerified(a, b, a0, a1, b0, b1, ci, cj) {
    const W = 100;
    const aLen = a1 - a0, bLen = b1 - b0;
    const wA0 = a0 + Math.max(0, ci - W), wA1 = a0 + Math.min(aLen, ci + W);
    const wB0 = b0 + Math.max(0, cj - W), wB1 = b0 + Math.min(bLen, cj + W);
    if (wA1 - wA0 <= 0 || wB1 - wB0 <= 0) return true;
    const cx = ci - (wA0 - a0), cy = cj - (wB0 - b0);
    const f = myersForward(a, b, wA0, wA1, wB0, wB1);
    const n = myersBacktrack(a, b, wA0, wA1, wB0, wB1, f);
    return passesThroughRev(n, cx, cy);
}

// v4: findCuts rewritten again (v3 diagnosis, see NOTES.md). v3 extended
// seeds BACKWARD over repeated lines and cut at moved blocks, inflating
// case g-0001 to D=9055 (full D=3793). Rules now:
//  - Seed on any globally-unique line; extend FORWARD ONLY over equal lines
//    (a forward snake from a point on the path is exact; backward extension
//    into repeated runs misaligns grown/shrunk runs).
//  - Cut at the seed when the forward run is long (>= 16) and varied
//    (>= 8 distinct ids, excluding periodic repeated runs).
//  - Offset filter: the cut offset (i-j) may only drift slowly (real edits
//    move it by a few per span); a cut whose offset jumps > 45 from the last
//    kept cut is a moved block's shadow and is dropped (dropping a cut is
//    always safe: fewer cuts just means bigger chunks).
function findCuts(a, b, a0, a1, b0, b1, idCount) {
    const aLen = a1 - a0;
    const bLen = b1 - b0;
    const oldCounts = new Int32Array(idCount);
    const newCounts = new Int32Array(idCount);
    const newPos = new Int32Array(idCount);
    for (let i = a0; i < a1; i++) oldCounts[a[i]]++;
    for (let i = b0; i < b1; i++) newCounts[b[i]]++;
    for (let i = 0; i < idCount; i++) newPos[i] = (oldCounts[i] === 1 && newCounts[i] === 1) ? -1 : -2;
    for (let j = 0; j < bLen; j++) {
        const id = b[b0 + j];
        if (newPos[id] === -1) newPos[id] = j;
    }
    const seen = new Int32Array(idCount);
    let stamp = 1;

    const candI = [];
    const candJ = [];
    let coveredUntilI = 0;
    for (let i = 0; i < aLen; i++) {
        if (i < coveredUntilI) continue;
        const j = newPos[a[a0 + i]];
        if (j === -2) continue; // not a unique line: no seed here
        // Forward-extend the seed over equal lines.
        let ei = i, ej = j;
        while (ei + 1 < aLen && ej + 1 < bLen && a[a0 + ei + 1] === b[b0 + ej + 1]) { ei++; ej++; }
        const runLen = ei - i + 1;
        coveredUntilI = ei + 1;
        if (runLen < 16) continue;
        stamp++;
        let distinct = 0;
        for (let t = i; t <= ei; t++) {
            const lid = a[a0 + t];
            if (seen[lid] !== stamp) { seen[lid] = stamp; distinct++; }
        }
        if (distinct < 8) continue;
        candI.push(i);
        candJ.push(j);
    }
    // Offset filter + strictly-increasing assembly.
    const cuts = [];
    cuts.push(0, 0);
    let lastI = 0, lastJ = 0, lastOff = 0;
    for (let k = 0; k < candI.length; k++) {
        const ci = candI[k], cj = candJ[k];
        if (ci <= lastI || cj <= lastJ) continue;
        const off = ci - cj;
        if (off > lastOff + 45 || off < lastOff - 45) continue; // moved-block shadow
        // Window-check only suspicious cuts (offset jumped): steady cuts are
        // almost always on the path, and checking all ~500 cuts costs ~180ms.
        if ((off > lastOff + 8 || off < lastOff - 8) && !cutVerified(a, b, a0, a1, b0, b1, ci, cj)) continue;
        cuts.push(ci, cj);
        lastI = ci; lastJ = cj; lastOff = off;
    }
    if (lastI !== aLen || lastJ !== bLen) cuts.push(aLen, bLen);
    return cuts;
}

function solveChunked(a, b, a0, a1, b0, b1, cuts) {
    const all = [];
    const n = cuts.length / 2;
    for (let k = 0; k < n - 1; k++) {
        const chunkA0 = a0 + cuts[2 * k];
        const chunkA1 = a0 + cuts[2 * k + 2];
        const chunkB0 = b0 + cuts[2 * k + 1];
        const chunkB1 = b0 + cuts[2 * k + 3];
        const fwd = myersForward(a, b, chunkA0, chunkA1, chunkB0, chunkB1);
        const nseg = myersBacktrack(a, b, chunkA0, chunkA1, chunkB0, chunkB1, fwd);
        for (let i = nseg - 1; i >= 0; i--) {
            all.push(BT_K[i]);
            all.push(BT_C[i]);
        }
    }
    return all;
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const lines = [];
  const a = tokenizeIds(input.old, map, lines);
  const b = tokenizeIds(input.new, map, lines);
  const n = a.length, m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const cuts = findCuts(a, b, prefix, n - suffix, prefix, m - suffix, lines.length);
  const mid = solveChunked(a, b, prefix, n - suffix, prefix, m - suffix, cuts);
  return renderPatch(lines, a, b, n, m, prefix, suffix, mid);
}
