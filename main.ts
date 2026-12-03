// Nonogram solver for make.fun's "Build the best nonogram solver" bounty.
//
// One self-contained program: it reads every instance under the input directory (puzzle.txt: width, height,
// then one clue line per row and per column), solves each puzzle, and writes solution.txt grids of '#' and '.'.
//
// Method, in layers, all deterministic (budgets count line solves, never the clock, so two runs agree byte for
// byte):
//   1. Exact line solving: for one line, a forward/backward dynamic program over block placements decides, for
//      every cell, whether any placement consistent with the clue and the known cells fills it and whether any
//      leaves it empty; a cell only one way round is forced, and no placement at all is a contradiction.
//   2. Propagation: lines that changed push their crossing lines onto a queue until a fixed point.
//   3. Probing: each unknown cell is tried both ways on copies; a value that contradicts is ruled out, and the
//      cells both trials settle the same way are kept. Repeated to a fixed point where it pays.
//   4. Depth-first search over the propagated grid, branching on a cell of the line with the fewest unknowns,
//      with propagation (and probing, while the grid is small enough) at every node.
//
// A puzzle the search cannot finish inside its work budget is answered with its propagated grid, unknowns
// written empty: a well-formed answer worth nothing, never a crash or a missing file.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Exact line solving
// ---------------------------------------------------------------------------

// Scratch space shared by every line solve (a line is at most 70 cells with at most 35 blocks here, but the
// buffers grow to whatever a puzzle asks for).
let scratchLen = 0;
let lineCells = new Int8Array(0);
let noFillPref = new Int32Array(0); // known-empty cells in [0, i)
let noEmptyPref = new Int32Array(0); // known-filled cells in [0, i)
let fwd = new Uint8Array(0);
let bwd = new Uint8Array(0);
let fillMark = new Int32Array(0);

function growScratch(L, k) {
  if (L <= scratchLen) return;
  scratchLen = Math.max(L, scratchLen * 2, 128);
  lineCells = new Int8Array(scratchLen);
  noFillPref = new Int32Array(scratchLen + 1);
  noEmptyPref = new Int32Array(scratchLen + 1);
  fwd = new Uint8Array((scratchLen + 2) * (scratchLen + 1));
  bwd = new Uint8Array((scratchLen + 2) * (scratchLen + 1));
  fillMark = new Int32Array(scratchLen + 1);
}

// Solve one line exactly. `cells` holds the line's current states (length L), `clue` its block lengths.
// Writes the deduced states into `out` (length L) and returns true, or returns false on contradiction.
function solveLine(cells, L, clue, out) {
  const k = clue.length;
  growScratch(L, k);
  for (let i = 0; i < L; i++) {
    const c = cells[i];
    lineCells[i] = c;
    noFillPref[i + 1] = noFillPref[i] + (c === EMPTY ? 1 : 0);
    noEmptyPref[i + 1] = noEmptyPref[i] + (c === FILLED ? 1 : 0);
  }
  const noEmptyIn = (a, b) => noFillPref[b] - noFillPref[a] === 0; // no known-empty in [a, b): a block fits there
  const noFilledIn = (a, b) => noEmptyPref[b] - noEmptyPref[a] === 0; // no known-filled in [a, b): all gap
  const W1 = L + 1;
  // fwd[j * W1 + i]: blocks 0..j-1 can be placed inside [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilledIn(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0; // blocks in an empty prefix: impossible
  for (let j = 0; j < k; j++) bwd[j * W1 + L] = 0; // blocks in an empty suffix: impossible unless none remain
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      // Cell i-1 is a gap after the first j blocks.
      if (fwd[base + i - 1] === 1 && lineCells[i - 1] !== FILLED) ok = 1;
      // Block j-1 ends at i.
      const s = i - len;
      if (!ok && s >= 0 && noEmptyIn(s, i)) {
        if (j === 1) ok = fwd[s];
        else if (s >= 1 && lineCells[s - 1] !== FILLED) ok = fwd[prev + s - 1];
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j * W1 + i]: blocks j..k-1 can be placed inside [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W1 + i] = noFilledIn(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W1;
    const next = (j + 1) * W1;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      // Cell i is a gap before blocks j..k-1.
      if (lineCells[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      // Block j starts at i.
      const e = i + len;
      if (!ok && e <= L && noEmptyIn(i, e)) {
        if (j === k - 1) ok = bwd[k * W1 + e];
        else if (e < L && lineCells[e] !== FILLED) ok = bwd[next + e + 1];
      }
      bwd[base + i] = ok;
    }
  }
  // canEmpty[c]: a gap can sit at c, i.e. some split j with blocks 0..j-1 in [0, c) and j..k-1 in [c+1, L).
  // canFill[c]: some block placement covers c. fillMark is a difference array over covering placements.
  fillMark.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) out[c] = UNKNOWN;
  for (let c = 0; c < L; c++) {
    if (lineCells[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) {
        out[c] = EMPTY; // provisional: empty is possible; refined below
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const next = (j + 1) * W1;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmptyIn(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && lineCells[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W1 + e] === 1;
      else right = e < L && lineCells[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let cover = 0;
  for (let c = 0; c < L; c++) {
    cover += fillMark[c];
    const canFill = cover > 0 || lineCells[c] === FILLED;
    const canEmpty = out[c] === EMPTY || lineCells[c] === EMPTY;
    if (!canFill && !canEmpty) return false;
    out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Belief propagation over the same line placements, counted instead of weighed boolean: a forward/backward
// dynamic program in log space gives, for one line, every cell's probability of being filled under the
// placements weighted by the priors the crossing lines currently believe. Rows and columns take turns
// informing each other; on the big, dense, weakly-constrained puzzles where exact propagation settles
// almost nothing, these beliefs still point at the planted grid, and the near-certain cells can be fixed
// (decimated) a batch at a time, each batch rechecked by the exact machinery before it is trusted.
// ---------------------------------------------------------------------------

const NEG = -1e15; // "impossible" in log space; weights are clamped away from 0 and 1, so nothing reaches it honestly
let bpMaxL = 0;
let bpMaxK = 0;
let logF = new Float64Array(0);
let logB = new Float64Array(0);
let lfPref = new Float64Array(0);
let lePref = new Float64Array(0);
let lgF = new Float64Array(0); // per-cell log weights, cached once per line call
let lgE = new Float64Array(0);
let scaleF = new Float64Array(0); // per-row log scales of the linear-space counting DP
let scaleB = new Float64Array(0);
let blockProb = new Float64Array(0); // P(block j starts at s) for the current j, by s
let blockPref = new Float64Array(0);

function growBp(L, k) {
  if (L <= bpMaxL && k <= bpMaxK) return;
  bpMaxL = Math.max(L, bpMaxL * 2, 128);
  bpMaxK = Math.max(k, bpMaxK * 2, 64);
  logF = new Float64Array((bpMaxK + 1) * (bpMaxL + 1));
  logB = new Float64Array((bpMaxK + 1) * (bpMaxL + 1));
  lfPref = new Float64Array(bpMaxL + 1);
  lePref = new Float64Array(bpMaxL + 1);
  lgF = new Float64Array(bpMaxL);
  lgE = new Float64Array(bpMaxL);
  scaleF = new Float64Array(bpMaxK + 1);
  scaleB = new Float64Array(bpMaxK + 1);
  blockProb = new Float64Array(bpMaxL + 1);
  blockPref = new Float64Array(bpMaxL + 2);
}

function logSum2(a, b) {
  if (a < NEG / 2) return b;
  if (b < NEG / 2) return a;
  const m = a > b ? a : b;
  return m + Math.log1p(Math.exp(-Math.abs(a - b)));
}

// The filled-probability of every cell of one line: `wf`/`we` are the per-cell prior weights for filled and
// empty (they need not sum to 1), `out` receives probabilities in [0, 1]. The placements of the clue's blocks
// are counted with the forward/backward recurrences of the exact line solver, sums in place of ors, in
// linear space: each DP row is rescaled to a maximum of 1 as it is computed and the log of the scale is
// kept per row, so the block-start probabilities can be reassembled with one exponential per block. (The
// log-space version of this DP needed several thousand exp/log calls per line and made belief propagation
// several times slower than it had to be.)
function linePosteriors(clue, wf, we, L, out) {
  const k = clue.length;
  if (k === 0) {
    out.fill(0, 0, L);
    return;
  }
  growBp(L, k);
  const W1 = bpMaxL + 1;
  // Prefix products of the empty weights (row 0 of F, row k of B) and of the filled weights (segment
  // weights as ratios, with a direct-product fallback when a prefix underflows).
  lfPref[0] = 1;
  lePref[0] = 1;
  for (let i = 0; i < L; i++) {
    lfPref[i + 1] = lfPref[i] * wf[i];
    lePref[i + 1] = lePref[i] * we[i];
  }
  const segW = (a, b) => {
    const pa = lfPref[a];
    if (pa > 0) {
      const r = lfPref[b] / pa;
      if (Number.isFinite(r)) return r;
    }
    let p = 1;
    for (let i = a; i < b; i++) p *= wf[i];
    return p;
  };
  // F row 0: blocks none, all gaps. Unscaled (log scale 0).
  for (let i = 0; i <= L; i++) logF[i] = lePref[i];
  scaleF[0] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    logF[base] = 0;
    let max = 0;
    for (let i = 1; i <= L; i++) {
      let v = logF[base + i - 1] * we[i - 1];
      if (i >= len) {
        const s = i - len;
        const before = j === 1 ? logF[s] : s === 0 ? 0 : logF[prev + s - 1] * we[s - 1];
        v += segW(s, i) * before;
      }
      logF[base + i] = v;
      if (v > max) max = v;
    }
    if (max > 0) {
      const inv = 1 / max;
      for (let i = 0; i <= L; i++) logF[base + i] *= inv;
    }
    scaleF[j] = scaleF[j - 1] + Math.log(max > 0 ? max : 1);
  }
  // B row k: blocks none left, all gaps from i to the end. Unscaled; suffix products computed directly
  // (a ratio of two prefix products could meet 0/0 after underflow).
  logB[k * W1 + L] = 1;
  for (let i = L - 1; i >= 0; i--) logB[k * W1 + i] = logB[k * W1 + i + 1] * we[i];
  scaleB[k] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W1;
    const next = (j + 1) * W1;
    logB[base + L] = 0;
    let max = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = logB[base + i + 1] * we[i];
      const e = i + len;
      if (e <= L) {
        const after = j === k - 1 ? logB[k * W1 + e] : e === L ? 0 : logB[next + e + 1] * we[e];
        v += segW(i, e) * after;
      }
      logB[base + i] = v;
      if (v > max) max = v;
    }
    if (max > 0) {
      const inv = 1 / max;
      for (let i = 0; i <= L; i++) logB[base + i] *= inv;
    }
    scaleB[j] = scaleB[j + 1] + Math.log(max > 0 ? max : 1);
  }
  out.fill(0, 0, L);
  const zScaled = logF[k * W1 + L];
  if (!(zScaled > 0)) return; // no placement carries weight (weights contradict): leave zeros
  // For each block, the probability it starts at each s; a sliding sum over the starts covering a cell
  // gives that cell's filled probability.
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const next = (j + 1) * W1;
    const expo = scaleF[j] + scaleB[j + 1] - scaleF[k];
    const wj = Math.exp(expo < -300 ? -300 : expo > 300 ? 300 : expo) / zScaled;
    blockPref[0] = 0;
    for (let s = 0; s + len <= L; s++) {
      const left = j === 0 ? logF[s] : s === 0 ? 0 : logF[j * W1 + s - 1] * we[s - 1];
      const e = s + len;
      const right = j === k - 1 ? logB[k * W1 + e] : e === L ? 0 : logB[next + e + 1] * we[e];
      blockProb[s] = left * segW(s, e) * right * wj;
    }
    const last = L - len;
    for (let s = 0; s <= last; s++) blockPref[s + 1] = blockPref[s] + blockProb[s];
    for (let c = 0; c < L; c++) {
      const hi = Math.min(c, last);
      const lo = Math.max(0, c - len + 1);
      if (hi >= lo) out[c] += blockPref[hi + 1] - blockPref[lo];
    }
  }
  for (let c = 0; c < L; c++) out[c] = out[c] < 0 ? 0 : out[c] > 1 ? 1 : out[c];
}

// ---------------------------------------------------------------------------
// Min-conflicts repair: given a complete assignment (typically the belief propagation MAP grid, which on
// the hardest draws satisfies all but a dozen or so lines), walk it to a fully satisfying grid by always
// attacking a violated line. A line's cost is the minimum number of non-fixed cells that must flip for the
// line to satisfy its clue, computed by a min-plus version of the placement DP; a step takes the violated
// line's own cheapest repair cells and flips the one whose crossing line suffers least. Deterministic
// throughout: ties always resolve to the lowest index, and a tabu tenure plus a sideways-move allowance
// keep the walk out of the shallowest local minima.
// ---------------------------------------------------------------------------

const INF_COST = 1e9;
let mcMaxL = 0;
let mcMaxK = 0;
let mcDp = new Int32Array(0);
let mcChoice = new Int8Array(0);
let mcPrefE = new Int32Array(0); // cost of cell t being empty in the current assignment, prefix sums
let mcPrefF = new Int32Array(0); // cost of cell t being filled
let mcPrefFE = new Int32Array(0); // count of fixed-EMPTY cells, prefix
let mcPrefFF = new Int32Array(0); // count of fixed-FILLED cells, prefix

function growMc(L, k) {
  if (L <= mcMaxL && k <= mcMaxK) return;
  mcMaxL = Math.max(L, mcMaxL * 2, 128);
  mcMaxK = Math.max(k, mcMaxK * 2, 64);
  mcDp = new Int32Array((mcMaxK + 1) * (mcMaxL + 1));
  mcChoice = new Int8Array((mcMaxK + 1) * (mcMaxL + 1));
  mcPrefE = new Int32Array(mcMaxL + 1);
  mcPrefF = new Int32Array(mcMaxL + 1);
  mcPrefFE = new Int32Array(mcMaxL + 1);
  mcPrefFF = new Int32Array(mcMaxL + 1);
}

// The minimum flips for one line to satisfy its clue, and (when `placement` is given) one cheapest
// placement achieving it. `cells` is the current assignment, `fixed` the cells that may not move.
function lineMinCost(clue, cells, fixed, L, placement) {
  const k = clue.length;
  growMc(L, k);
  const W1 = mcMaxL + 1;
  mcPrefE[0] = 0;
  mcPrefF[0] = 0;
  mcPrefFE[0] = 0;
  mcPrefFF[0] = 0;
  for (let i = 0; i < L; i++) {
    const f = fixed[i];
    mcPrefE[i + 1] = mcPrefE[i] + (f ? (cells[i] === EMPTY ? 0 : INF_COST) : cells[i] === FILLED ? 1 : 0);
    mcPrefF[i + 1] = mcPrefF[i] + (f ? (cells[i] === FILLED ? 0 : INF_COST) : cells[i] === EMPTY ? 1 : 0);
    mcPrefFE[i + 1] = mcPrefFE[i] + (f && cells[i] === EMPTY ? 1 : 0);
    mcPrefFF[i + 1] = mcPrefFF[i] + (f && cells[i] === FILLED ? 1 : 0);
  }
  const emptyCost = (a, b) => (mcPrefFF[b] - mcPrefFF[a] > 0 ? INF_COST : mcPrefE[b] - mcPrefE[a]);
  const segCost = (a, b) => (mcPrefFE[b] - mcPrefFE[a] > 0 ? INF_COST : mcPrefF[b] - mcPrefF[a]);
  for (let i = 0; i <= L; i++) mcDp[i] = emptyCost(0, i);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    mcDp[base] = INF_COST;
    mcChoice[base] = 0;
    for (let i = 1; i <= L; i++) {
      let best = mcDp[base + i - 1] + (mcPrefFF[i] - mcPrefFF[i - 1] > 0 ? INF_COST : mcPrefE[i] - mcPrefE[i - 1]);
      let choice = 0;
      if (i >= len) {
        const s = i - len;
        const before = j === 1 ? mcDp[s] : s === 0 ? INF_COST : mcDp[prev + s - 1] + (mcPrefFF[s] - mcPrefFF[s - 1] > 0 ? INF_COST : mcPrefE[s] - mcPrefE[s - 1]);
        const via = before + segCost(s, i);
        if (via < best) {
          best = via;
          choice = 1;
        }
      }
      mcDp[base + i] = best > INF_COST ? INF_COST : best;
      mcChoice[base + i] = choice;
    }
  }
  const total = mcDp[k * W1 + L];
  if (placement) {
    placement.fill(EMPTY, 0, L);
    let i = L;
    for (let j = k; j >= 1; j--) {
      const len = clue[j - 1];
      // Walk back over the gap cells this row's boundary absorbed.
      while (i > 0 && mcChoice[j * W1 + i] === 0) i--;
      const s = i - len;
      for (let t = s; t < i; t++) placement[t] = FILLED;
      i = s;
      if (j > 1) i--; // the separator before this block
    }
  }
  return total;
}

// ---------------------------------------------------------------------------
// A puzzle and its propagation state
// ---------------------------------------------------------------------------

class Solver {
  constructor(width, height, rows, cols) {
    this.W = width;
    this.H = height;
    this.rowClues = rows;
    this.colClues = cols;
    this.work = 0; // line solves spent, the one currency every budget is paid in
    this.rowLine = new Int8Array(width);
    this.colLine = new Int8Array(height);
    this.lineOut = new Int8Array(Math.max(width, height));
  }

  // Propagate `grid` from the given dirty lines to a fixed point.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  propagate(grid, budget, dirtyRows, dirtyCols) {
    const { W, H } = this;
    const rowDirty = dirtyRows;
    const colDirty = dirtyCols;
    for (;;) {
      let any = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        any = true;
        const base = y * W;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[base + x];
          this.rowLine[x] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) return 'budget';
        if (!solveLine(this.rowLine, W, this.rowClues[y], this.lineOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          const v = this.lineOut[x];
          if (v !== this.rowLine[x]) {
            grid[base + x] = v;
            colDirty[x] = 1;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        any = true;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          this.colLine[y] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) return 'budget';
        if (!solveLine(this.colLine, H, this.colClues[x], this.lineOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          const v = this.lineOut[y];
          if (v !== this.colLine[y]) {
            grid[y * W + x] = v;
            rowDirty[y] = 1;
          }
        }
      }
      if (!any) break;
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    // No unknowns left is not yet a solution: a line that filled up purely through crossing deductions was
    // skipped above (nothing unknown to solve), so its clue was never checked as a whole. Verify every line.
    return this.verifyGrid(grid) ? 'solved' : 'contradiction';
  }

  // Whether a fully assigned grid satisfies every row and column clue, by counting block runs per line.
  verifyGrid(grid) {
    const { W, H } = this;
    for (let y = 0; y < H; y++) {
      const clue = this.rowClues[y];
      let ci = 0;
      let run = 0;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) {
          if (ci >= clue.length || clue[ci] !== run) return false;
          ci++;
          run = 0;
        }
      }
      if (run > 0) {
        if (ci >= clue.length || clue[ci] !== run) return false;
        ci++;
      }
      if (ci !== clue.length) return false;
    }
    for (let x = 0; x < W; x++) {
      const clue = this.colClues[x];
      let ci = 0;
      let run = 0;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) {
          if (ci >= clue.length || clue[ci] !== run) return false;
          ci++;
          run = 0;
        }
      }
      if (run > 0) {
        if (ci >= clue.length || clue[ci] !== run) return false;
        ci++;
      }
      if (ci !== clue.length) return false;
    }
    return true;
  }

  propagateAll(grid, budget) {
    const dr = new Uint8Array(this.H).fill(1);
    const dc = new Uint8Array(this.W).fill(1);
    return this.propagate(grid, budget, dr, dc);
  }

  // One propagation on a copy of `grid` with `cell` set to `value`; only the cell's row and column start dirty.
  trial(grid, cell, value, budget) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const status = this.propagate(g, budget, dr, dc);
    return { grid: g, status };
  }

  // Probing on `grid` (changed in place); the caller has already propagated it to a fixed point with unknowns
  // left, so probing starts straight into trials. Each pass walks the cells unknown at its start: a cell whose
  // trial contradicts is set the other way (the surviving trial's grid is already propagated, so it is adopted
  // whole), and where both trials survive, the cells they settle the same way are merged in and propagated
  // from just their own lines. Passes repeat until one moves nothing. Returns propagate()'s status vocabulary.
  probe(grid, budget, priority = null) {
    const { W, H } = this;
    for (let moved = true; moved; ) {
      moved = false;
      const unknowns = [];
      if (priority) {
        const seen = new Set();
        for (const i of priority) {
          if (grid[i] === UNKNOWN && !seen.has(i)) {
            unknowns.push(i);
            seen.add(i);
          }
        }
        for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN && !seen.has(i)) unknowns.push(i);
      } else {
        for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
      }
      for (const cell of unknowns) {
        if (grid[cell] !== UNKNOWN) continue;
        const a = this.trial(grid, cell, FILLED, budget);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        if (a.status === 'budget') return 'budget';
        const b = this.trial(grid, cell, EMPTY, budget);
        if (b.status === 'budget') return 'budget';
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
        } else {
          // Both values survive: keep whatever both trials settled the same way.
          const dr = new Uint8Array(H);
          const dc = new Uint8Array(W);
          let changed = false;
          for (const i of unknowns) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              dr[(i / W) | 0] = 1;
              dc[i % W] = 1;
              changed = true;
            }
          }
          if (changed) {
            const status = this.propagate(grid, budget, dr, dc);
            if (status !== 'stuck') return status;
            moved = true;
          }
        }
        if (this.work > budget) return 'budget';
      }
    }
    return 'stuck';
  }

  // The branch cell: the first unknown cell of the line (row or column) holding the fewest unknowns.
  branchCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      const base = y * W;
      for (let x = 0; x < W; x++) {
        if (grid[base + x] === UNKNOWN) {
          n++;
          if (first < 0) first = base + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    return best;
  }

  countUnknown(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // Belief propagation over `grid`'s unknown cells, with proper factor-to-cell messages: a line's message to
  // a cell is its posterior for that cell with the cell's own incoming prior divided back out, so no cell
  // ever hears its own opinion echoed. (Feeding posteriors back as priors instead collapses the whole grid
  // into a confident, wrong fixed point within a few sweeps.) Rows and columns alternate, damped, until the
  // messages settle or the sweep cap is hit. Returns the combined per-cell filled-belief (known cells 0/1).
  computeBeliefs(grid, sweeps) {
    const { W, H } = this;
    const n = W * H;
    if (!this.rowMsg || this.rowMsg.length !== n) {
      this.rowMsg = new Float64Array(n);
      this.colMsg = new Float64Array(n);
      if (this.bpInit === 2) {
        // Per-line densities: each message starts from its own line's fill ratio — a more informed start
        // that lands in a different, often far better, fixed point than the global density.
        for (let y = 0; y < H; y++) {
          let f = 0;
          for (const b of this.rowClues[y]) f += b;
          for (let x = 0; x < W; x++) this.rowMsg[y * W + x] = f / W;
        }
        for (let x = 0; x < W; x++) {
          let f = 0;
          for (const b of this.colClues[x]) f += b;
          for (let y = 0; y < H; y++) this.colMsg[y * W + x] = f / H;
        }
      } else {
        let filled = 0;
        for (const clue of this.rowClues) for (const b of clue) filled += b;
        const d0 = filled / n;
        this.rowMsg.fill(d0);
        this.colMsg.fill(d0);
      }
    }
    const rowMsg = this.rowMsg;
    const colMsg = this.colMsg;
    const L = Math.max(W, H);
    const wf = new Float64Array(L);
    const we = new Float64Array(L);
    const post = new Float64Array(L);
    const EPS = 1e-10;
    const clampP = (p) => (p < EPS ? EPS : p > 1 - EPS ? 1 - EPS : p);
    // One direction's pass: for every line, run the counting DP with the other direction's messages as
    // priors, then divide each cell's prior out of its posterior to get this direction's new message.
    const pass = (isRow, msg, prior) => {
      let delta = 0;
      const lines = isRow ? H : W;
      const len = isRow ? W : H;
      for (let li = 0; li < lines; li++) {
        for (let t = 0; t < len; t++) {
          const idx = isRow ? li * W + t : t * W + li;
          const g = grid[idx];
          if (g === FILLED) { wf[t] = 1 - EPS; we[t] = EPS; }
          else if (g === EMPTY) { wf[t] = EPS; we[t] = 1 - EPS; }
          else { const p = clampP(prior[idx]); wf[t] = p; we[t] = 1 - p; }
        }
        linePosteriors(isRow ? this.rowClues[li] : this.colClues[li], wf, we, len, post);
        this.work += 2; // a counting DP costs roughly two exact line solves; one budget governs every stage
        for (let t = 0; t < len; t++) {
          const idx = isRow ? li * W + t : t * W + li;
          if (grid[idx] !== UNKNOWN) continue;
          const p = clampP(prior[idx]);
          const mf = post[t] / p;
          const me = (1 - post[t]) / (1 - p);
          const m = mf + me === 0 ? 0.5 : mf / (mf + me);
          const next = clampP(msg[idx] * 0.4 + m * 0.6);
          const d = Math.abs(next - msg[idx]);
          if (d > delta) delta = d;
          msg[idx] = next;
        }
      }
      return delta;
    };
    for (let sweep = 0; sweep < sweeps; sweep++) {
      const d1 = pass(true, rowMsg, colMsg);
      const d2 = pass(false, colMsg, rowMsg);
      if (Math.max(d1, d2) < 2e-4) break;
    }
    const beliefs = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      if (grid[i] === FILLED) { beliefs[i] = 1; continue; }
      if (grid[i] === EMPTY) { beliefs[i] = 0; continue; }
      const r = rowMsg[i];
      const c = colMsg[i];
      const a = r * c;
      const b = (1 - r) * (1 - c);
      beliefs[i] = a + b === 0 ? 0.5 : a / (a + b);
    }
    return beliefs;
  }

  // Repair of a complete assignment `start` (which must agree with `grid`'s known cells) by line flips:
  // each step takes a violated line and sets it to its cheapest placement outright (see lineMinCost), so
  // the line is satisfied and the crossing lines absorb the damage; the objective is the total min-flip
  // cost over all lines. Single-cell min-conflicts stalls on the plateaus these random grids are full of;
  // whole-line moves cross them. A short line tabu, a periodic deterministic perturbation (flip the
  // least-believed cell of a violated line), and a best-so-far restart keep the walk moving. Returns a
  // fully satisfying grid, or null when the step budget runs out first. Fixed cells never move.
  repairFrom(grid, start, maxSteps, beliefs = null, workCap = Infinity) {
    const { W, H } = this;
    const A = start.slice();
    const fixed = new Uint8Array(W * H);
    for (let i = 0; i < A.length; i++) fixed[i] = grid[i] === UNKNOWN ? 0 : 1;
    const L = Math.max(W, H);
    const lineCells = new Int8Array(L);
    const lineFixed = new Uint8Array(L);
    const placement = new Int8Array(L);
    const rowCost = new Int32Array(H);
    const colCost = new Int32Array(W);
    const loadRow = (y) => {
      for (let x = 0; x < W; x++) { lineCells[x] = A[y * W + x]; lineFixed[x] = fixed[y * W + x]; }
    };
    const loadCol = (x) => {
      for (let y = 0; y < H; y++) { lineCells[y] = A[y * W + x]; lineFixed[y] = fixed[y * W + x]; }
    };
    const costRow = (y) => { loadRow(y); return lineMinCost(this.rowClues[y], lineCells, lineFixed, W, null); };
    const costCol = (x) => { loadCol(x); return lineMinCost(this.colClues[x], lineCells, lineFixed, H, null); };
    let total = 0;
    for (let y = 0; y < H; y++) { rowCost[y] = costRow(y); total += rowCost[y]; }
    for (let x = 0; x < W; x++) { colCost[x] = costCol(x); total += colCost[x]; }
    if (total >= INF_COST) return null;
    let best = A.slice();
    let bestTotal = total;
    const lineTabu = new Int32Array(H + W).fill(-1);
    let sinceBest = 0;
    for (let step = 0; step < maxSteps && total > 0; step++) {
      this.work += 15; // a line flip costs a placement DP plus the crossing lines it touches
      if (this.work > workCap) return null;
      // Pick the most violated line that is not tabu (rows and columns in one index space).
      let pick = -1;
      let pickCost = 0;
      for (let y = 0; y < H; y++) {
        if (rowCost[y] > pickCost && lineTabu[y] <= step) { pickCost = rowCost[y]; pick = y; }
      }
      for (let x = 0; x < W; x++) {
        if (colCost[x] > pickCost && lineTabu[H + x] <= step) { pickCost = colCost[x]; pick = H + x; }
      }
      if (pick < 0) {
        // Everything violated is tabu: take the most violated line regardless.
        for (let y = 0; y < H; y++) if (rowCost[y] > pickCost) { pickCost = rowCost[y]; pick = y; }
        for (let x = 0; x < W; x++) if (colCost[x] > pickCost) { pickCost = colCost[x]; pick = H + x; }
        if (pick < 0) break;
      }
      const isRow = pick < H;
      const li = isRow ? pick : pick - H;
      if (isRow) loadRow(li); else loadCol(li);
      const c = lineMinCost(isRow ? this.rowClues[li] : this.colClues[li], lineCells, lineFixed, isRow ? W : H, placement);
      if (c <= 0 || c >= INF_COST) { lineTabu[pick] = step + 3; continue; }
      // Apply the placement to the line; recompute the cost of every crossing line a changed cell touches.
      // The picked line's cells and fixed mask are snapshotted first: the crossing-cost calls reload the
      // shared line buffers, and reading them mid-loop would compare the placement against the wrong line.
      const pickCells = lineCells.slice();
      const pickFixed = lineFixed.slice();
      const lineLen = isRow ? W : H;
      for (let t = 0; t < lineLen; t++) {
        if (pickFixed[t] || placement[t] === pickCells[t]) continue;
        const idx = isRow ? li * W + t : t * W + li;
        A[idx] = placement[t];
        if (isRow) {
          const nc = costCol(t);
          total += nc - colCost[t];
          colCost[t] = nc;
        } else {
          const nc = costRow(t);
          total += nc - rowCost[t];
          rowCost[t] = nc;
        }
      }
      if (isRow) { total += 0 - rowCost[li]; rowCost[li] = 0; }
      else { total += 0 - colCost[li]; colCost[li] = 0; }
      lineTabu[pick] = step + 7;
      sinceBest++;
      if (total < bestTotal) {
        bestTotal = total;
        best = A.slice();
        sinceBest = 0;
      }
      if (sinceBest >= 150) {
        // Perturb: back to the best assignment, then flip the least-believed free cell of a violated line.
        A.set(best);
        for (let y = 0; y < H; y++) rowCost[y] = costRow(y);
        for (let x = 0; x < W; x++) colCost[x] = costCol(x);
        total = bestTotal;
        let cell = -1;
        let cellCert = Infinity;
        for (let i = 0; i < A.length; i++) {
          if (fixed[i]) continue;
          const inBadLine = rowCost[(i / W) | 0] > 0 || colCost[i % W] > 0;
          if (!inBadLine) continue;
          const cert = beliefs ? Math.abs(beliefs[i] - 0.5) : ((i * 2654435761) % 997) / 997;
          if (cert < cellCert) { cellCert = cert; cell = i; }
        }
        if (cell >= 0) {
          A[cell] = A[cell] === FILLED ? EMPTY : FILLED;
          const cy = (cell / W) | 0;
          const cx = cell % W;
          const nr = costRow(cy);
          const nc = costCol(cx);
          total += nr - rowCost[cy] + nc - colCost[cx];
          rowCost[cy] = nr;
          colCost[cx] = nc;
        }
        lineTabu.fill(-1);
        sinceBest = 0;
      }
    }
    // Even a failed walk leaves its best assignment behind: its violated region is smaller than the
    // start's, so the exact finishers get an easier neighborhood from it.
    this.lastRepair = { grid: best, cost: bestTotal };
    return bestTotal === 0 ? best : null;
  }

  // Large-neighborhood completion: freeze every MAP cell outside the MAP's own violated rows and columns
  // to its MAP value, and re-solve exactly with only the violated region free. The satisfied frame is
  // dense, so propagation cascades through the free cells and the exact search faces a small core. If the
  // frame itself is inconsistent, or the region proves unsatisfiable, returns null (the caller can widen
  // the region or fall through to the other finishers).
  lnsComplete(grid, mapGrid, budget, widen) {
    const { W, H } = this;
    const badRow = new Uint8Array(H);
    const badCol = new Uint8Array(W);
    const L = Math.max(W, H);
    const cells = new Int8Array(L);
    const noFixed = new Uint8Array(L);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) cells[x] = mapGrid[y * W + x];
      if (lineMinCost(this.rowClues[y], cells, noFixed, W, null) > 0) badRow[y] = 1;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) cells[y] = mapGrid[y * W + x];
      if (lineMinCost(this.colClues[x], cells, noFixed, H, null) > 0) badCol[x] = 1;
    }
    if (widen) {
      const br = badRow.slice();
      const bc = badCol.slice();
      for (let y = 0; y < H; y++) if (br[y]) { if (y > 0) badRow[y - 1] = 1; if (y + 1 < H) badRow[y + 1] = 1; }
      for (let x = 0; x < W; x++) if (bc[x]) { if (x > 0) badCol[x - 1] = 1; if (x + 1 < W) badCol[x + 1] = 1; }
    }
    const sub = grid.slice();
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (sub[i] === UNKNOWN && !badRow[y] && !badCol[x]) sub[i] = mapGrid[i];
      }
    }
    const st = this.propagateAll(sub, budget);
    if (st === 'solved') return sub;
    if (st !== 'stuck') return null;
    this.budgetHit = false;
    const dr = new Uint8Array(H).fill(1);
    const dc = new Uint8Array(W).fill(1);
    return this.search(sub, budget, PROBE_BELOW, dr, dc, this.lastBeliefs ?? null);
  }

  // Propagate, then probe with the probing work capped: cap exhaustion reads as 'stuck' (inconclusive),
  // never as a contradiction, so a capped settle is a sound consistency test — just a shallow one.
  settleCapped(grid, budget, cap, priority = null) {
    const st = this.propagateAll(grid, budget);
    if (st !== 'stuck') return st;
    const capped = this.probe(grid, Math.min(budget, this.work + cap), priority);
    return capped === 'budget' ? 'stuck' : capped;
  }

  // Try to fix a batch of cells (indices, with the value each should take in `values`) on `grid`, trusting
  // the batch only if a capped settle (propagation plus probing, the batch's own cells probed first) stays
  // consistent. A contradicting batch is bisected and retried half by half; a single contradicting cell is
  // itself a sound deduction — the cell must hold the opposite value — so it is flipped, but only if the
  // flipped state also passes the settle. Every adoption is settle-verified at its own composition; a
  // 'contradiction' return means the (sub)batch as a whole was rejected, though sub-batches adopted
  // earlier in the recursion stay adopted. (An earlier version wrote flips straight into the grid without
  // verifying them, so one poisoned batch could leave the grid itself contradictory and every later
  // deduction — flips included — was built on sand.)
  fixBatch(grid, cells, values, budget) {
    const trialGrid = grid.slice();
    for (let t = 0; t < cells.length; t++) trialGrid[cells[t]] = values[t];
    const st = this.settleCapped(trialGrid, budget, 4000, cells);
    if (st !== 'contradiction') {
      grid.set(trialGrid);
      return st;
    }
    if (cells.length === 1) {
      const flipped = grid.slice();
      flipped[cells[0]] = values[0] === FILLED ? EMPTY : FILLED;
      const st2 = this.settleCapped(flipped, budget, 4000, cells);
      if (st2 === 'contradiction') return 'contradiction';
      grid.set(flipped);
      return st2;
    }
    const mid = cells.length >> 1;
    const first = this.fixBatch(grid, cells.slice(0, mid), values.slice(0, mid), budget);
    if (first !== 'stuck') return first;
    return this.fixBatch(grid, cells.slice(mid), values.slice(mid), budget);
  }

  // Forget the current BP messages, so the next computeBeliefs starts over with the given initialization
  // (0: the puzzle's global density; 2: per-line densities).
  resetBeliefs(mode = 0) {
    this.rowMsg = null;
    this.colMsg = null;
    this.bpInit = mode;
  }

  // One full belief-propagation pipeline over `grid` (which it does not mutate): converge the beliefs,
  // then the MAP grid, min-conflicts repair, and large-neighborhood completion from the walk's best
  // assignment, narrow then widened. Returns a verified solution grid, or null.
  bpPipeline(grid, budget, cap) {
    const beliefs = this.computeBeliefs(grid, 220);
    this.lastBeliefs = beliefs;
    const mapGrid = grid.slice();
    for (let i = 0; i < mapGrid.length; i++) {
      if (mapGrid[i] === UNKNOWN) mapGrid[i] = beliefs[i] >= 0.5 ? FILLED : EMPTY;
    }
    this.lastMap = mapGrid;
    if (this.verifyGrid(mapGrid)) return mapGrid;
    const repaired = this.repairFrom(grid, mapGrid, 6000, beliefs, Math.min(cap, this.work + 90000));
    if (repaired) return repaired;
    if (this.lastRepair && this.lastRepair.cost > 0) {
      for (const widen of [false, true]) {
        if (this.work > cap) return null;
        const done = this.lnsComplete(grid, this.lastRepair.grid, Math.min(budget, cap, this.work + 60000), widen);
        if (done) return done;
      }
    }
    return null;
  }

  // Interleaved decimation: belief propagation and anchoring alternate from a fresh start — a few sweeps,
  // fix the most certain batch (settle-verified through fixBatch), a few more sweeps on the anchored grid,
  // and so on. Anchoring while the beliefs are still fluid keeps the fixed point forming around verified
  // cells instead of hardening into a wrong cluster first, which is what dooms decimation from a single
  // converged run on the hardest draws. Works on the grid in place; returns 'solved' | 'stuck' | 'budget'.
  bpDecimate(grid, budget) {
    let status = this.propagateAll(grid, budget);
    if (status !== 'stuck') return status;
    this.resetBeliefs();
    this.bpHistory = [];
    let failures = 0;
    for (let round = 0; round < 60; round++) {
      if (this.work > budget) return 'budget';
      const beliefs = this.computeBeliefs(grid, 8);
      this.lastBeliefs = beliefs;
      const unknowns = [];
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
      if (unknowns.length <= 200) return 'stuck';
      unknowns.sort((a, b) => Math.abs(beliefs[b] - 0.5) - Math.abs(beliefs[a] - 0.5));
      const batch = [];
      const values = [];
      for (const i of unknowns) {
        if (batch.length >= 120) break;
        if (Math.abs(beliefs[i] - 0.5) < 0.49 && batch.length >= 20) break;
        batch.push(i);
        values.push(beliefs[i] >= 0.5 ? FILLED : EMPTY);
      }
      if (batch.length === 0) return 'stuck';
      const snapshot = grid.slice();
      const st = this.fixBatch(grid, batch, values, budget);
      if (st === 'solved') return 'solved';
      if (st === 'budget') return 'budget';
      let changed = false;
      for (let i = 0; i < grid.length; i++) if (grid[i] !== snapshot[i]) { changed = true; break; }
      if (changed) {
        this.bpHistory.push(snapshot);
        failures = 0;
      } else if (++failures >= 3) {
        return 'stuck';
      }
    }
    return 'stuck';
  }

  // Decimation: rounds of belief propagation; each round takes every unknown cell whose combined belief is
  // at least the round's threshold certain, most certain first, and fixes them through fixBatch, whose
  // capped-settle test (propagation plus probing) catches the wrong fixes propagation alone would miss.
  // Each round that changes the grid leaves its pre-round snapshot in this.decHistory, so solve()'s peel
  // loop can still back out a round if the final search proves its givens unsatisfiable. Messages persist
  // between rounds, so later rounds are warm and cheap.
  decimate(grid, budget) {
    let status = this.propagateAll(grid, budget);
    if (status !== 'stuck') return status;
    // Fresh messages: decimation's rounds form their own trajectory, and reusing a converged (possibly
    // wrong-cluster) fixed point's messages measurably degrades the batches.
    this.resetBeliefs();
    this.decHistory = [];
    // The state to rebuild from if the fixes prove poisonous, and the fixes themselves (with the certainty
    // that chose them), so solve() can unfix the least certain ones and rebuild.
    this.decBase = grid.slice();
    this.decFixes = [];
    const thresholds = [0.995, 0.99, 0.98, 0.96, 0.93, 0.9, 0.85, 0.8];
    for (let round = 0; round < thresholds.length; round++) {
      if (this.work > budget) return 'budget';
      const beliefs = this.computeBeliefs(grid, round === 0 ? 40 : 14);
      this.lastBeliefs = beliefs;
      const thr = thresholds[round];
      const cells = [];
      const values = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        if (beliefs[i] >= thr) { cells.push(i); values.push(FILLED); }
        else if (beliefs[i] <= 1 - thr) { cells.push(i); values.push(EMPTY); }
      }
      if (cells.length === 0) continue;
      const snapshot = grid.slice();
      const order = cells.map((_, t) => t).sort((a, b) =>
        Math.abs(beliefs[cells[b]] - 0.5) - Math.abs(beliefs[cells[a]] - 0.5));
      const sortedCells = order.map((t) => cells[t]);
      const sortedValues = order.map((t) => values[t]);
      const st = this.fixBatch(grid, sortedCells, sortedValues, budget);
      // Record the round's net effect by diffing, not by the candidate list: a bisecting fixBatch can
      // adopt sub-batches and verified flips even when the batch as a whole reports 'contradiction', and
      // the recovery rebuild in solve() must reproduce the grid as it actually stands.
      for (let i = 0; i < grid.length; i++) {
        if (snapshot[i] === UNKNOWN && grid[i] !== UNKNOWN) {
          this.decFixes.push({ cell: i, value: grid[i], cert: Math.abs(beliefs[i] - 0.5) });
        }
      }
      if (st === 'solved') return 'solved';
      if (st === 'budget' || this.work > budget) return 'budget';
      let changed = false;
      for (let i = 0; i < grid.length; i++) if (grid[i] !== snapshot[i]) { changed = true; break; }
      if (changed) this.decHistory.push(snapshot);
      if (st === 'contradiction') break;
    }
    return 'stuck';
  }

  // Depth-first search. `probeBelow` is the unknown-cell count at or under which nodes probe before branching.
  // A node inherits only the lines its branch cell touches as dirty: the parent's grid was already propagated,
  // so re-solving just those lines (and whatever they wake) is the whole cost of settling a child.
  // Returns a solved grid, or null when the budget ran out or the tree held no solution.
  search(grid, budget, probeBelow, dirtyRows, dirtyCols, beliefs = null) {
    if (this.work > budget) {
      this.budgetHit = true;
      return null;
    }
    const status = this.settle(grid, budget, probeBelow, dirtyRows, dirtyCols);
    if (status === 'solved') return grid;
    if (status !== 'stuck') {
      if (status === 'budget') this.budgetHit = true;
      return null;
    }
    let cell = -1;
    let order = [FILLED, EMPTY];
    if (beliefs) {
      // Branch on the most certain cell the beliefs have not already settled, likeliest value first: on the
      // big random grids this follows the planted structure instead of wandering it.
      let bestCert = -1;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const cert = Math.abs(beliefs[i] - 0.5);
        if (cert > bestCert) {
          bestCert = cert;
          cell = i;
        }
      }
      if (cell >= 0 && beliefs[cell] < 0.5) order = [EMPTY, FILLED];
    }
    if (cell < 0) cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const value of order) {
      const child = grid.slice();
      child[cell] = value;
      const dr = new Uint8Array(this.H);
      const dc = new Uint8Array(this.W);
      dr[(cell / this.W) | 0] = 1;
      dc[cell % this.W] = 1;
      const solved = this.search(child, budget, probeBelow, dr, dc, beliefs);
      if (solved) return solved;
      if (this.work > budget) {
        this.budgetHit = true;
        return null;
      }
    }
    return null;
  }

  settle(grid, budget, probeBelow, dirtyRows, dirtyCols) {
    const status = this.propagate(grid, budget, dirtyRows, dirtyCols);
    if (status !== 'stuck') return status;
    // Probing at every node is what makes these puzzles tractable at all: plain propagation plus guessing
    // wanders, while one probing pass usually collapses the ambiguous core or exposes the contradiction.
    return this.probe(grid, budget);
  }

  // Solve one puzzle within `budget` line solves. Always returns a full grid (unknowns left as UNKNOWN).
  solve(budget) {
    const grid = new Int8Array(this.W * this.H);
    const dr = new Uint8Array(this.H).fill(1);
    const dc = new Uint8Array(this.W).fill(1);
    let status = this.propagate(grid, budget, dr, dc);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return grid;
    let beliefs = null;
    let mapGrid = null;
    if (this.countUnknown(grid) > 900) {
      // The big dense tier: exact methods settle almost nothing, so beliefs lead. The pipeline (converged
      // belief propagation → MAP grid → repair → large-neighborhood completion) runs twice from different
      // message initializations, because on the hardest draws the first fixed point is a wrong cluster and
      // the second initialization lands in a different one. (Belief propagation needs its few hundred
      // sweeps: stopping early is what makes its confident cells untrustworthy.)
      const startWork = this.work;
      const caps = [startWork + 190000, budget - 60000];
      for (let attempt = 0; attempt < 2; attempt++) {
        this.resetBeliefs(attempt === 0 ? 0 : 2);
        const done = this.bpPipeline(grid, budget, caps[attempt]);
        beliefs = this.lastBeliefs ?? beliefs;
        mapGrid = this.lastMap ?? mapGrid;
        if (done) {
          grid.set(done);
          return grid;
        }
        if (this.work > budget) return grid;
      }
      // Otherwise decimation fixes the near-certain cells in trusted batches and the search below finishes
      // whatever core remains, ordered by the same beliefs.
      status = this.decimate(grid, budget);
      if (status === 'solved') return grid;
      if (status === 'budget') return grid;
      // Even a 'contradiction' from decimation goes to the search below: it can only mean an early batch
      // poisoned the grid, and the peel loop is exactly the cure.
      beliefs = this.lastBeliefs ?? beliefs;
    }
    // A search that returns with the tree exhausted and the budget unspent has *proved* the current givens
    // unsatisfiable: decimation fixed cells wrongly somewhere propagation could not see. The proof is
    // usually shallow (the contradiction sits near the surface), so first unfix the least certain
    // decimation fixes in batches and rebuild from the pre-decimation grid; only when the fixes run out
    // does the loop fall back to peeling whole decimation rounds off their snapshots.
    if (this.decFixes && this.decFixes.length > 0 && mapGrid) {
      // Suspects first: the decimation fixes lying in a row or column the MAP grid itself violates. A wrong
      // cluster contradicts the clues exactly there; fixes in satisfied lines are almost always sound.
      const suspect = new Uint8Array(this.W * this.H);
      {
        const L = Math.max(this.W, this.H);
        const cells = new Int8Array(L);
        const noFixed = new Uint8Array(L);
        for (let y = 0; y < this.H; y++) {
          for (let x = 0; x < this.W; x++) cells[x] = mapGrid[y * this.W + x];
          if (lineMinCost(this.rowClues[y], cells, noFixed, this.W, null) > 0) {
            for (let x = 0; x < this.W; x++) suspect[y * this.W + x] = 1;
          }
        }
        for (let x = 0; x < this.W; x++) {
          for (let y = 0; y < this.H; y++) cells[y] = mapGrid[y * this.W + x];
          if (lineMinCost(this.colClues[x], cells, noFixed, this.H, null) > 0) {
            for (let y = 0; y < this.H; y++) suspect[y * this.W + x] = 1;
          }
        }
      }
      const fixes = this.decFixes.slice().sort((a, b) =>
        (suspect[b.cell] - suspect[a.cell]) || (a.cert - b.cert));
      for (let attempt = 0; attempt < 8 && fixes.length > 0; attempt++) {
        this.budgetHit = false;
        const fr = new Uint8Array(this.H).fill(1);
        const fc = new Uint8Array(this.W).fill(1);
        const found = this.search(grid, Math.min(budget, this.work + 40000), PROBE_BELOW, fr, fc, beliefs);
        if (found) return found;
        if (this.budgetHit) break;
        fixes.splice(0, 128);
        const rebuilt = this.decBase.slice();
        for (const f of fixes) rebuilt[f.cell] = f.value;
        grid.set(rebuilt);
        const st = this.propagateAll(grid, budget);
        if (st === 'solved') return grid;
        if (st === 'budget') return grid;
      }
    }
    for (;;) {
      this.budgetHit = false;
      const fr = new Uint8Array(this.H).fill(1);
      const fc = new Uint8Array(this.W).fill(1);
      const solved = this.search(grid, budget, PROBE_BELOW, fr, fc, beliefs);
      if (solved) return solved;
      if (this.budgetHit || !this.decHistory || this.decHistory.length === 0) return grid;
      grid.set(this.decHistory.pop());
    }
  }
}

// Probing pays while the unknown count is at most this; past it, plain propagation plus search is faster.
const PROBE_BELOW = 260;

// Per-puzzle work budgets in line solves, scaled by area so the whole set stays far inside the shared wall on
// any one CPU: the four big puzzles get the deep budgets, the small ones need far less than theirs.
// One work budget per puzzle governs every stage (exact line solves, BP counting DPs and repair steps all
// charge against it), sized so that even a set where several puzzles exhaust their budgets outright still
// finishes far inside the harness's 60-second wall: the budget is a deterministic work count, never a
// clock, so the program's two runs produce byte-identical output.
function budgetFor(width, height) {
  const area = width * height;
  if (area <= 700) return 60000;
  if (area <= 1600) return 160000;
  if (area <= 2600) return 280000;
  return 420000;
}

// ---------------------------------------------------------------------------
// Instance files
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(width, height, grid) {
  const rows = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols);
  const grid = solver.solve(budgetFor(puzzle.width, puzzle.height));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle.width, puzzle.height, grid));
}
