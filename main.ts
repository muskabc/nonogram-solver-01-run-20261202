// Nonogram solver for make.fun nonogram-solver-01.
// Method: exact line solving by a forward/backward reachability DP over a
// block-run automaton, propagation to a fixed point, then search. Small and
// medium puzzles use single-cell probing at every search node (try each
// unknown cell both ways; a contradicting value is ruled out and cells both
// trials agree on are forced) with depth-first branching. Large puzzles,
// where probing settles almost nothing, use plain incremental depth-first
// search instead. All search is budgeted in line-solve work units only,
// never by the clock, so two runs write identical bytes. An instance that
// exhausts its budget is answered with the most-settled partial grid found
// (unknown cells written as empty), so every instance is always answered
// in format.
// Cells: 0 unknown, 1 filled, 2 empty. Plain JavaScript (Node 22 strips
// types; no annotations are used).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/).map(Number);
  const width = parts[0];
  const height = parts[1];
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Build the run automaton for one clue.
// States are (blockIndex j, current run r) with 0 <= r <= clue[j]; plus the
// terminal state (k, 0). Encoded as flat ids with precomputed transitions.
function buildAutomaton(clue) {
  const k = clue.length;
  const blockOf = [];
  const runOf = [];
  const idOf = new Map();
  const add = (j, r) => {
    const key = j * 1000 + r;
    if (!idOf.has(key)) {
      idOf.set(key, blockOf.length);
      blockOf.push(j);
      runOf.push(r);
    }
    return idOf.get(key);
  };
  for (let j = 0; j < k; j++) for (let r = 0; r <= clue[j]; r++) add(j, r);
  add(k, 0);
  const S = blockOf.length;
  const onFilled = new Int32Array(S).fill(-1);
  const onEmpty = new Int32Array(S).fill(-1);
  for (let s = 0; s < S; s++) {
    const j = blockOf[s];
    const r = runOf[s];
    if (j === k) {
      onEmpty[s] = s; // terminal: only empties may follow
      continue;
    }
    if (r === 0) {
      onEmpty[s] = s;
      onFilled[s] = add(j, 1);
    } else if (r < clue[j]) {
      onFilled[s] = add(j, r + 1);
    } else {
      // block complete: next cell must be empty, moving to the next block
      onEmpty[s] = add(j + 1, 0);
    }
  }
  const start = add(0, 0);
  const accept = new Uint8Array(S);
  accept[add(k, 0)] = 1;
  if (k > 0) accept[add(k - 1, clue[k - 1])] = 1;
  return { S, onFilled, onEmpty, start, accept };
}

// Solve one line exactly. `line` holds current cells; forced cells are
// written to `out`. Returns false on contradiction (no arrangement fits).
// Scratch arrays fwd/bwd are reused across calls (sized by the caller).
function solveLine(auto, line, out, scratch) {
  const L = line.length;
  const S = auto.S;
  const fwd = scratch.fwd;
  const bwd = scratch.bwd;
  const stride = S;
  fwd.fill(0, 0, (L + 1) * stride);
  bwd.fill(0, 0, (L + 1) * stride);
  fwd[auto.start] = 1;
  for (let i = 0; i < L; i++) {
    const c = line[i];
    const base = i * stride;
    const next = (i + 1) * stride;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (c !== EMPTY) {
        const t = auto.onFilled[s];
        if (t >= 0) fwd[next + t] = 1;
      }
      if (c !== FILLED) {
        const t = auto.onEmpty[s];
        if (t >= 0) fwd[next + t] = 1;
      }
    }
  }
  const endBase = L * stride;
  let anyAccept = false;
  for (let s = 0; s < S; s++) {
    if (auto.accept[s] && fwd[endBase + s]) {
      bwd[endBase + s] = 1;
      anyAccept = true;
    }
  }
  if (!anyAccept) return false;
  for (let i = L - 1; i >= 0; i--) {
    const c = line[i];
    const base = i * stride;
    const next = (i + 1) * stride;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      let ok = false;
      if (c !== EMPTY) {
        const t = auto.onFilled[s];
        if (t >= 0 && bwd[next + t]) ok = true;
      }
      if (!ok && c !== FILLED) {
        const t = auto.onEmpty[s];
        if (t >= 0 && bwd[next + t]) ok = true;
      }
      if (ok) bwd[base + s] = 1;
    }
  }
  for (let i = 0; i < L; i++) {
    const c = line[i];
    if (c !== UNKNOWN) {
      out[i] = c;
      continue;
    }
    const base = i * stride;
    const next = (i + 1) * stride;
    let canFill = false;
    let canEmpty = false;
    for (let s = 0; s < S; s++) {
      if (!bwd[base + s]) continue;
      const tf = auto.onFilled[s];
      if (tf >= 0 && bwd[next + tf]) canFill = true;
      const te = auto.onEmpty[s];
      if (te >= 0 && bwd[next + te]) canEmpty = true;
      if (canFill && canEmpty) break;
    }
    if (!canFill && !canEmpty) return false;
    out[i] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

class Solver {
  constructor(puzzle) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rowClues = puzzle.rows;
    this.colClues = puzzle.cols;
    this.rowAutos = puzzle.rows.map(buildAutomaton);
    this.colAutos = puzzle.cols.map(buildAutomaton);
    const maxStates = Math.max(
      ...this.rowAutos.map((a) => a.S),
      ...this.colAutos.map((a) => a.S),
      1,
    );
    const maxLen = Math.max(this.W, this.H);
    this.scratch = {
      fwd: new Uint8Array((maxLen + 1) * maxStates),
      bwd: new Uint8Array((maxLen + 1) * maxStates),
    };
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
    this.work = 0;
    this.budget = Infinity;
    this.best = null; // best partial grid seen (most cells settled)
    this.bestSettled = -1;
    // Probing pays off on small/medium puzzles; on large ones it settles
    // almost nothing per work unit, so plain search is used there.
    this.useProbing = this.W * this.H <= 2500;
  }

  noteBest(grid) {
    let settled = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] !== UNKNOWN) settled++;
    if (settled > this.bestSettled) {
      this.bestSettled = settled;
      this.best = grid.slice();
    }
  }

  // Propagate line solving to a fixed point. dirtyRows/dirtyCols are
  // Uint8Array flags (null = all lines). Returns 'solved' | 'stuck' |
  // 'contradiction' | 'budget'.
  propagate(grid, dirtyRows, dirtyCols) {
    const { W, H } = this;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x];
          this.rowBuf[x] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) return 'budget';
        if (!solveLine(this.rowAutos[y], this.rowBuf, this.rowOut, this.scratch)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          this.colBuf[y] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) return 'budget';
        if (!solveLine(this.colAutos[x], this.colBuf, this.colOut, this.scratch)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { W, H } = this;
    const clueOf = (get, n) => {
      const out = [];
      let run = 0;
      for (let i = 0; i < n; i++) {
        if (get(i) === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(clueOf((x) => grid[y * W + x], W), this.rowClues[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!same(clueOf((y) => grid[y * W + x], H), this.colClues[x])) return false;
    }
    return true;
  }

  // One probing trial: set `cell` to `value` on a copy and propagate.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const status = this.propagate(g, dr, dc);
    return { grid: g, status };
  }

  // Probing: line solving, then each unknown cell tried both ways. A value
  // that contradicts is ruled out; cells both trials agree on are forced.
  // Repeats until a full pass moves nothing. Mutates `grid`.
  probe(grid) {
    let status = this.propagate(grid, null, null);
    if (status !== 'stuck') return status;
    this.noteBest(grid);
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'budget') return 'budget';
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'budget') return 'budget';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            status = this.propagate(grid, null, null);
            if (status !== 'stuck') return status;
          }
        }
        if (changed) {
          moved = true;
          this.noteBest(grid);
        }
      }
    }
    return 'stuck';
  }

  // Branch cell: first unknown cell of the line with fewest unknowns.
  branchCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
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

  // Depth-first search. With probing, every node probes first; without,
  // nodes propagate incrementally from the branched cell. Returns a solved
  // grid or null (contradiction everywhere / budget spent).
  search(grid, dirtyRows, dirtyCols) {
    let status;
    if (this.useProbing) {
      status = this.probe(grid);
    } else {
      status = this.propagate(grid, dirtyRows, dirtyCols);
    }
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    this.noteBest(grid);
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(this.H);
      const dc = new Uint8Array(this.W);
      dr[(cell / this.W) | 0] = 1;
      dc[cell % this.W] = 1;
      const found = this.search(g, dr, dc);
      if (found) return found;
      if (this.work > this.budget) return null;
    }
    return null;
  }

  solve(budget) {
    this.budget = budget;
    this.work = 0;
    const grid = new Int8Array(this.W * this.H);
    const found = this.search(grid, null, null);
    if (found) return found;
    return this.best ?? grid;
  }
}

function solvePuzzle(puzzle, budget) {
  const solver = new Solver(puzzle);
  const grid = solver.solve(budget);
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let line = '';
    for (let x = 0; x < puzzle.width; x++) {
      line += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    rows.push(line);
  }
  return { text: rows.join('\n') + '\n', work: solver.work };
}

// Work budget per instance, in line solves, scaled by area and capped, so
// the whole set of ten stays well inside the 60-second wall on one CPU.
// A global cap across the set bounds the worst case when several instances
// are hard. Instances are processed in sorted order (smallest tiers first
// in this competition's sets), so the cap is spent where it pays off.
function budgetFor(puzzle) {
  const area = puzzle.width * puzzle.height;
  return Math.min(90000, Math.max(60000, area * 160));
}
const GLOBAL_BUDGET = 450000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let spent = 0;
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const budget = Math.max(2000, Math.min(budgetFor(puzzle), GLOBAL_BUDGET - spent));
  const { text, work } = solvePuzzle(puzzle, budget);
  spent += work;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text);
}
