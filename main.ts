// Nonogram solver: exact line DP, propagation, probing, placement-branching DFS.
// Deterministic: budgets are counted in line analyses, never in wall time; no
// clock, no randomness, no environment reads beyond the input/output dirs.
//
// Usage: MAKEFUN_INPUT_DIR=<dir> MAKEFUN_OUTPUT_DIR=<dir> node main.ts
// Reads <input>/<id>/puzzle.txt for every id, writes <output>/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const DEBUG = process.env.NONO_DEBUG === '1';

// ---------------------------------------------------------------------------
// Work accounting. Every line analysis costs 1 unit; the whole run is bounded
// by work, so two executions always produce the same bytes.
// ---------------------------------------------------------------------------
export let workUsed = 0;
export let workLimit = 0;

// ---------------------------------------------------------------------------
// Scratch buffers, reused by every line analysis (no per-call allocation).
// Lines are at most ~128 cells with at most ~64 blocks in this competition.
// ---------------------------------------------------------------------------
const MAXL = 128;
const MAXK = 64;
const S = {
  filledBefore: new Int32Array(MAXL + 1),
  emptyBefore: new Int32Array(MAXL + 1),
  fwd: new Uint8Array((MAXK + 1) * (MAXL + 1)),
  bwd: new Uint8Array((MAXK + 1) * (MAXL + 2)),
  cnt: new Float64Array((MAXK + 1) * (MAXL + 1)),
  forced: new Int8Array(MAXL),
  // Difference array for the can-fill marking: diff[s]++/diff[e]-- per
  // feasible block, then a prefix sum gives the fillable cells.
  diff: new Int32Array(MAXL + 1),
  // Reused propagation buffers (propagate is never re-entrant).
  rowDirty: new Uint8Array(MAXL),
  colDirty: new Uint8Array(MAXL),
  rowBuf: new Int8Array(MAXL),
  colBuf: new Int8Array(MAXL),
};

// Prefix counts of known FILLED / known EMPTY in `cells` (length L), kept in
// the scratch buffers S.filledBefore / S.emptyBefore for direct use by the
// DP loops (no closure calls in the hot paths).
function prefixCounts(cells, L) {
  const fb = S.filledBefore;
  const eb = S.emptyBefore;
  fb[0] = 0;
  eb[0] = 0;
  for (let i = 0; i < L; i++) {
    fb[i + 1] = fb[i] + (cells[i] === FILLED ? 1 : 0);
    eb[i + 1] = eb[i] + (cells[i] === EMPTY ? 1 : 0);
  }
}

// Forward feasibility table: fwd[j*(L+1)+i] says blocks 0..j-1 fit in [0, i).
// Returns false when no placement fits at all.
function forwardTable(cells, clue, L, k) {
  const W = L + 1;
  const fwd = S.fwd;
  const eb = S.emptyBefore;
  for (let i = 0; i <= L; i++) fwd[i] = S.filledBefore[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    fwd[row] = 0; // no blocks fit in zero cells
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && fwd[row + i - 1]) ok = 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && eb[i] - eb[s] === 0) {
          if (j === 1) {
            if (fwd[s]) ok = 1;
          } else if (s >= 1 && cells[s - 1] !== FILLED && fwd[prev + s - 1]) {
            ok = 1;
          }
        }
      }
      fwd[row + i] = ok;
    }
  }
  return fwd[k * W + L] === 1;
}

// Backward feasibility table: bwd[j*(L+2)+i] says blocks j..k-1 fit in [i, L).
function backwardTable(cells, clue, L, k) {
  const BW = L + 2;
  const bwd = S.bwd;
  const fb = S.filledBefore;
  for (let i = 0; i <= L; i++) bwd[k * BW + i] = fb[L] - fb[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * BW;
    const next = (j + 1) * BW;
    bwd[row + L] = 0; // blocks cannot start past the end
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (cells[i] !== FILLED && bwd[row + i + 1]) ok = 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && S.emptyBefore[e] - S.emptyBefore[i] === 0) {
          if (j === k - 1) {
            if (bwd[k * BW + e]) ok = 1;
          } else if (e < L && cells[e] !== FILLED && bwd[next + e + 1]) {
            ok = 1;
          }
        }
      }
      bwd[row + i] = ok;
    }
  }
}

// ---------------------------------------------------------------------------
// Full line analysis: {ok, forced, count}. `forced` is a view of a reused
// scratch buffer: read it before the next line analysis. The count is the
// number of fitting placements, capped; pass needCount=false to skip the
// counting pass when only the forced cells are needed (probing trials).
// ---------------------------------------------------------------------------
const COUNT_CAP = 100000;

export function analyzeLine(cells, clue, needCount = true) {
  workUsed++;
  const L = cells.length;
  const k = clue.length;
  prefixCounts(cells, L);
  const eb = S.emptyBefore;
  const W = L + 1;
  if (!forwardTable(cells, clue, L, k)) return { ok: false, forced: null, count: 0 };
  backwardTable(cells, clue, L, k);
  const fwd = S.fwd;
  const bwd = S.bwd;
  const BW = L + 2;
  const forced = S.forced;
  const diff = S.diff;
  diff.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (cells[c] !== UNKNOWN) {
      forced[c] = cells[c];
      continue;
    }
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] && bwd[j * BW + c + 1]) {
        canEmpty = 1;
        break;
      }
    }
    forced[c] = canEmpty ? UNKNOWN : FILLED;
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (eb[s + len] - eb[s] > 0) continue;
      const leftOk =
        j === 0 ? !!fwd[s] : s >= 1 && cells[s - 1] !== FILLED && !!fwd[j * W + s - 1];
      if (!leftOk) continue;
      const e = s + len;
      const rightOk =
        j === k - 1
          ? !!bwd[k * BW + e]
          : e < L && cells[e] !== FILLED && !!bwd[(j + 1) * BW + e + 1];
      if (!rightOk) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    if (cells[c] === UNKNOWN && run === 0) forced[c] = EMPTY;
  }
  if (!needCount) return { ok: true, forced, count: 0 };
  // Placement count, capped, reusing the forward transitions.
  const cnt = S.cnt;
  for (let i = 0; i <= L; i++) cnt[i] = S.filledBefore[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    cnt[row] = 0; // no blocks fit in zero cells
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (cells[i - 1] !== FILLED) n += cnt[row + i - 1];
      const s = i - len;
      if (s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) n += cnt[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) n += cnt[prev + s - 1];
      }
      cnt[row + i] = n > COUNT_CAP ? COUNT_CAP : n;
    }
  }
  return { ok: true, forced, count: cnt[k * W + L] };
}

// Count-only line analysis: number of fitting placements, capped; 0 means
// the line contradicts the known cells. Cheaper than analyzeLine (one pass,
// no forced cells, no backward table).
export function lineCount(cells, clue) {
  workUsed++;
  const L = cells.length;
  const k = clue.length;
  prefixCounts(cells, L);
  const eb = S.emptyBefore;
  const W = L + 1;
  const cnt = S.cnt;
  for (let i = 0; i <= L; i++) cnt[i] = S.filledBefore[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    cnt[row] = 0; // no blocks fit in zero cells
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (cells[i - 1] !== FILLED) n += cnt[row + i - 1];
      const s = i - len;
      if (s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) n += cnt[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) n += cnt[prev + s - 1];
      }
      cnt[row + i] = n > COUNT_CAP ? COUNT_CAP : n;
    }
  }
  return cnt[k * W + L];
}

// ---------------------------------------------------------------------------
// Enumerate every placement of one line's blocks that fits the known cells,
// as a list of block-start arrays. Returns null when more than `cap`
// placements fit (caller falls back to single-cell branching).
// ---------------------------------------------------------------------------
export function enumeratePlacements(cells, clue, cap) {
  const L = cells.length;
  const k = clue.length;
  prefixCounts(cells, L);
  const fb = S.filledBefore;
  const eb = S.emptyBefore;
  if (!forwardTable(cells, clue, L, k)) return [];
  backwardTable(cells, clue, L, k);
  const fwd = S.fwd;
  const bwd = S.bwd;
  const W = L + 1;
  const BW = L + 2;
  const out = [];
  const starts = new Array(k);
  let overflow = false;
  const rec = (j, pos) => {
    if (overflow) return;
    if (j === k) {
      // No cells may remain FILLED after the last block; pos past the end
      // means the interval is empty.
      if (pos >= L || fb[L] - fb[pos] === 0) out.push(starts.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      if (out.length >= cap) {
        overflow = true;
        return;
      }
      if (eb[s + len] - eb[s] > 0) continue;
      const leftOk =
        j === 0 ? !!fwd[s] : s >= 1 && cells[s - 1] !== FILLED && !!fwd[j * W + s - 1];
      if (!leftOk) continue;
      const e = s + len;
      const rightOk =
        j === k - 1
          ? !!bwd[k * BW + e]
          : e < L && cells[e] !== FILLED && !!bwd[(j + 1) * BW + e + 1];
      if (!rightOk) continue;
      starts[j] = s;
      rec(j + 1, e + 1);
      if (overflow) return;
    }
  };
  rec(0, 0);
  return overflow ? null : out;
}

// ---------------------------------------------------------------------------
// Puzzle parsing and helpers.
// ---------------------------------------------------------------------------
export function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.length > 0);
  const [width, height] = lines[0].split(' ').map(Number);
  const clueOf = (s) => (s === '0' ? [] : s.split(' ').map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clueOf(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clueOf(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Placement counts cached by propagation for the grid it just settled, so
// branching can pick the most constrained line without re-analysing lines.
let curRowCount = null;
let curColCount = null;

// ---------------------------------------------------------------------------
// Propagation: line-solve dirty rows/columns to a fixed point.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'. The grid is
// modified in place. `track` refreshes the cached placement counts for the
// lines analysed (only for the grid the caller is actually settling, never
// for probing trials on copies).
// ---------------------------------------------------------------------------
export function propagate(p, grid, seedRows, seedCols, track) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = S.rowDirty;
  const colDirty = S.colDirty;
  rowDirty.fill(0, 0, H);
  colDirty.fill(0, 0, W);
  if (seedRows) {
    for (const y of seedRows) rowDirty[y] = 1;
  } else {
    rowDirty.fill(1, 0, H);
  }
  if (seedCols) {
    for (const x of seedCols) colDirty[x] = 1;
  } else {
    colDirty.fill(1, 0, W);
  }
  if (track) {
    curRowCount = new Float64Array(H).fill(Infinity);
    curColCount = new Float64Array(W).fill(Infinity);
  }
  const rowBuf = S.rowBuf.subarray(0, W);
  const colBuf = S.colBuf.subarray(0, H);
  let changed = true;
  while (changed) {
    changed = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (workUsed >= workLimit) return 'budget';
      const r = analyzeLine(rowBuf, rows[y], track);
      if (!r.ok) return 'contradiction';
      if (track) curRowCount[y] = r.count;
      for (let x = 0; x < W; x++) {
        if (r.forced[x] !== UNKNOWN && r.forced[x] !== rowBuf[x]) {
          grid[y * W + x] = r.forced[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (workUsed >= workLimit) return 'budget';
      const r = analyzeLine(colBuf, cols[x], track);
      if (!r.ok) return 'contradiction';
      if (track) curColCount[x] = r.count;
      for (let y = 0; y < H; y++) {
        if (r.forced[y] !== UNKNOWN && r.forced[y] !== colBuf[y]) {
          grid[y * W + x] = r.forced[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
    }
  }
  return countUnknown(grid) === 0 ? 'solved' : 'stuck';
}

// One probing trial on a cell: try it FILLED and EMPTY with propagation on
// copies. Returns 'solved' | 'contradiction' | 'budget' | 'stuck', and sets
// `out.moved` when the trial determined any cell of the grid.
function probeCell(p, grid, cell, out) {
  const { width: W } = p;
  const y = (cell / W) | 0;
  const x = cell % W;
  const gA = grid.slice();
  gA[cell] = FILLED;
  const sA = propagate(p, gA, [y], [x], false);
  if (sA === 'solved') {
    grid.set(gA);
    return 'solved';
  }
  if (workUsed >= workLimit) return 'budget';
  const gB = grid.slice();
  gB[cell] = EMPTY;
  const sB = propagate(p, gB, [y], [x], false);
  if (sB === 'solved' && sA === 'contradiction') {
    grid.set(gB);
    return 'solved';
  }
  if (sA === 'contradiction' && sB === 'contradiction') return 'contradiction';
  if (sA === 'contradiction') {
    grid.set(gB);
    out.moved = true;
  } else if (sB === 'contradiction') {
    grid.set(gA);
    out.moved = true;
  } else if (sA === 'stuck' && sB === 'stuck') {
    let agreed = false;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
        grid[i] = gA[i];
        agreed = true;
      }
    }
    if (agreed) {
      out.moved = true;
      const st = propagate(p, grid, null, null, true);
      if (st !== 'stuck') return st;
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Probing: for each unknown cell, try it FILLED and EMPTY with propagation on
// a copy. A value that contradicts is ruled out; cells both trials agree on
// are kept. Repeats until a full pass changes nothing or the work runs out.
// On a huge unknown set, a scout pass tries only the first few hundred
// cells first: if almost nothing is determined, the puzzle is loose and a
// full probe pass would burn work for nothing, so probing stops there.
// ---------------------------------------------------------------------------
const SCOUT_CELLS = 400;
const SCOUT_MIN_DETERMINED = 4;

export function probe(p, grid) {
  let status = propagate(p, grid, null, null, true);
  if (status !== 'stuck') return status;
  if (countUnknown(grid) > 2500) {
    const before = countUnknown(grid);
    const out = { moved: false };
    let tried = 0;
    for (let cell = 0; cell < grid.length && tried < SCOUT_CELLS; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      tried++;
      status = probeCell(p, grid, cell, out);
      if (status !== 'stuck') return status;
      if (workUsed >= workLimit) return 'budget';
    }
    if (before - countUnknown(grid) < SCOUT_MIN_DETERMINED) return 'stuck';
    status = propagate(p, grid, null, null, true);
    if (status !== 'stuck') return status;
  }
  for (let pass = 0; pass < 8; pass++) {
    let moved = false;
    const out = { moved: false };
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (workUsed >= workLimit) return 'budget';
      out.moved = false;
      status = probeCell(p, grid, cell, out);
      if (status !== 'stuck') return status;
      if (out.moved) moved = true;
      if (workUsed >= workLimit) return 'budget';
    }
    if (!moved) break;
    status = propagate(p, grid, null, null, true);
    if (status !== 'stuck') return status;
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// DFS: branch on the line (row or column) with the fewest consistent
// placements, trying each placement in turn. Falls back to a single-cell
// branch when a line has too many placements to enumerate. Returns a solved
// grid, or null. When `probeNodes` is set, each node is probed first (with
// a per-node work cap, so a probe that finds nothing cannot eat the whole
// budget): probing at the node prunes wrong branches far earlier than
// propagation alone, which is what makes the mid-size puzzles tractable.
// ---------------------------------------------------------------------------
const PLACEMENT_CAP = 2048;
const NODE_PROBE_CAP = 20000;

function pickBranch(p, grid) {
  const { width: W, height: H } = p;
  let best = null;
  for (let y = 0; y < H; y++) {
    const c = curRowCount[y];
    if (c === Infinity) continue;
    let unk = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unk++;
    if (unk === 0) continue;
    if (c > 1 && (!best || c < best.count)) best = { kind: 'row', index: y, count: c };
  }
  for (let x = 0; x < W; x++) {
    const c = curColCount[x];
    if (c === Infinity) continue;
    let unk = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unk++;
    if (unk === 0) continue;
    if (c > 1 && (!best || c < best.count)) best = { kind: 'col', index: x, count: c };
  }
  if (best) return best;
  // No cached count (line never analysed with unknowns, e.g. after a budget
  // cut): fall back to counting the lines directly, cheapest first.
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  for (let y = 0; y < H; y++) {
    let unk = 0;
    for (let x = 0; x < W; x++) {
      rowBuf[x] = grid[y * W + x];
      if (rowBuf[x] === UNKNOWN) unk++;
    }
    if (unk === 0) continue;
    if (workUsed >= workLimit) return null;
    const c = lineCount(rowBuf, p.rows[y]);
    if (c === 0) return { kind: 'dead' };
    if (c > 1 && (!best || c < best.count)) best = { kind: 'row', index: y, count: c };
  }
  for (let x = 0; x < W; x++) {
    let unk = 0;
    for (let y = 0; y < H; y++) {
      colBuf[y] = grid[y * W + x];
      if (colBuf[y] === UNKNOWN) unk++;
    }
    if (unk === 0) continue;
    if (workUsed >= workLimit) return null;
    const c = lineCount(colBuf, p.cols[x]);
    if (c === 0) return { kind: 'dead' };
    if (c > 1 && (!best || c < best.count)) best = { kind: 'col', index: x, count: c };
  }
  return best;
}

function applyPlacement(grid, p, kind, index, starts, clue) {
  const { width: W } = p;
  if (kind === 'row') {
    const base = index * W;
    for (let x = 0; x < W; x++) grid[base + x] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let c = starts[j]; c < starts[j] + clue[j]; c++) grid[base + c] = FILLED;
    }
  } else {
    for (let y = 0; y < p.height; y++) grid[y * W + index] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let c = starts[j]; c < starts[j] + clue[j]; c++) grid[c * W + index] = FILLED;
    }
  }
}

export function dfs(p, grid, depth, probeNodes = false) {
  const status = propagate(p, grid, null, null, true);
  if (status === 'solved') return grid;
  if (status !== 'stuck') return null;
  if (workUsed >= workLimit) return null;
  if (probeNodes) {
    const savedLimit = workLimit;
    workLimit = Math.min(workLimit, workUsed + NODE_PROBE_CAP);
    const ps = probe(p, grid);
    workLimit = savedLimit;
    if (ps === 'solved') return grid;
    if (ps === 'contradiction') return null;
    if (workUsed >= workLimit) return null;
  }
  const branch = pickBranch(p, grid);
  if (!branch || branch.kind === 'dead') return null;
  const { width: W, height: H } = p;
  const clue = branch.kind === 'row' ? p.rows[branch.index] : p.cols[branch.index];
  const len = branch.kind === 'row' ? W : H;
  const cells = new Int8Array(len);
  if (branch.kind === 'row') {
    for (let x = 0; x < W; x++) cells[x] = grid[branch.index * W + x];
  } else {
    for (let y = 0; y < H; y++) cells[y] = grid[y * W + branch.index];
  }
  const placements = enumeratePlacements(cells, clue, PLACEMENT_CAP);
  if (placements && placements.length > 0) {
    // Deterministic order: placements sorted by block starts, so the same
    // puzzle always tries them in the same order.
    placements.sort((a, b) => {
      for (let j = 0; j < a.length; j++) if (a[j] !== b[j]) return a[j] - b[j];
      return 0;
    });
    for (const starts of placements) {
      if (workUsed >= workLimit) return null;
      const g = grid.slice();
      applyPlacement(g, p, branch.kind, branch.index, starts, clue);
      const solved = dfs(p, g, depth + 1, probeNodes);
      if (solved) return solved;
    }
    return null;
  }
  // Too many placements: branch on one unknown cell of the line, FILLED first.
  let cell = -1;
  if (branch.kind === 'row') {
    for (let x = 0; x < W; x++) {
      if (grid[branch.index * W + x] === UNKNOWN) {
        cell = branch.index * W + x;
        break;
      }
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (grid[y * W + branch.index] === UNKNOWN) {
        cell = y * W + branch.index;
        break;
      }
    }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (workUsed >= workLimit) return null;
    const g = grid.slice();
    g[cell] = v;
    const solved = dfs(p, g, depth + 1, probeNodes);
    if (solved) return solved;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Solve one puzzle within its work budget. Always returns a grid (unknowns
// left as-is); the caller renders unknowns as '.'.
// ---------------------------------------------------------------------------
export function solvePuzzle(p, budget) {
  workUsed = 0;
  workLimit = budget;
  const grid = new Int8Array(p.width * p.height);
  let status = propagate(p, grid, null, null, true);
  if (status === 'solved') return { grid, solved: true, work: workUsed };
  if (status !== 'stuck') return { grid, solved: false, work: workUsed };
  const unkBefore = countUnknown(grid);
  status = probe(p, grid);
  if (status === 'solved') return { grid, solved: true, work: workUsed };
  if (status === 'stuck') {
    const unkAfter = countUnknown(grid);
    // A full probe pass that barely moves a huge unknown set means the
    // puzzle is loose (every line has tens of thousands of placements) and
    // a long DFS cannot help: give the search only a short budget and no
    // node probing. Otherwise the search probes at every node, which is
    // what makes the mid-size puzzles tractable.
    const loose = unkAfter > 500 && unkBefore - unkAfter < unkBefore / 10;
    if (loose) workLimit = Math.min(workLimit, workUsed + 15000);
    const solved = dfs(p, grid, 0, !loose);
    if (solved) return { grid: solved, solved: true, work: workUsed };
  }
  return { grid, solved: false, work: workUsed };
}

function render(grid, p) {
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) {
      s += grid[y * p.width + x] === FILLED ? '#' : '.';
    }
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: one run answers every instance. Puzzles are attempted smallest
// first so the cheap ones are banked, and the whole set shares one work
// pool: a puzzle gets at most its area-scaled cap, and never more than the
// pool has left. Budgets are work, never wall time.
// ---------------------------------------------------------------------------
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL_WORK_POOL = 350000;

const ids = readdirSync(INPUT).sort();
const puzzles = ids.map((id) => {
  const p = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  return { id, p, area: p.width * p.height };
});
puzzles.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));

let poolLeft = TOTAL_WORK_POOL;
for (const { id, p, area } of puzzles) {
  const cap = 20000 + 80 * area;
  const budget = Math.max(5000, Math.min(cap, poolLeft));
  const { grid, solved, work } = solvePuzzle(p, budget);
  poolLeft -= work;
  if (DEBUG) {
    console.error(`${id} ${p.width}x${p.height} solved=${solved} work=${work} poolLeft=${poolLeft}`);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), render(grid, p));
}
