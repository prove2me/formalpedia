-- Prove2me | solution 1 for LangtonsAnt.Bnd.block
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:55.708403+00:00
-- url     : https://prove2.me/submissions/d6e5f841-fe9a-4952-b5ae-878a504453eb

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_95.hex_b5.Thm_LangtonsAnt_run_col_of_not_visited

/-
A window of the grid as an array of bytes: a faster search for the highway of a single state.

The checker computes with a hash set of black cells (`CSt`), and a step of the ant costs a look-up
and an insertion or a deletion in that set. For the states with three near cells, of which there
are several thousand million, this file has a second representation: the cells `(x, y)` with
`o.x ≤ x < o.x + 512` and `o.y ≤ y < o.y + 512` are the bytes of an array, and all other cells
are white. A step reads and writes one byte.

* `wrun2` runs the ant in the window, and gives up when it would leave the window; `wrun2_sound`:
  what it returns is the state of the run.
* `wcert` tests the hypotheses of the Highway Lemma for a block on the smallest half-strip that
  contains the cells of the block, as `certChk` does. It cannot go through a list of the black
  cells; it goes through the cells of the half-strip up to a level above which no cell is black.
  Such a level is known for each of the four drifts (`Bound`, `Bnd`): a block raises it by at
  most 104.
* `wfind` is the search of `findSparse` in the window; `wfind_sound`: if it returns `true`, the
  state has a certificate of the Highway Lemma after some number of blocks.
* `fastNear` is the walk of `walkNear` for the last level: it keeps the window of the walk next
  to its hash set, and for a cell on which the ant stands for the first time it first tries
  `wfind` in a copy of the window with that cell made black, and `singleFrom` if that gives up.
  `fastNear_sound`: it closes what `walkNear singleFrom` closes.
* `single3` is the search for a state from its start: in a window first.

Nothing here is trusted beyond the kernel: the functions are proved correct for whatever they
return, and where the window is too small they return `false` and the caller takes the old way.
-/

namespace LangtonsAnt

/-! ### Arrays of bytes -/

/-! ### The window -/

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

theorem lev_step_le (d : Drift) (σ : State) : d.lev (step σ).pos ≤ d.lev σ.pos + 1 := by
  show d.lev (σ.pos + (turn σ).vec) ≤ d.lev σ.pos + 1
  generalize turn σ = t
  cases d <;> cases t <;> simp [Drift.lev, Drift.e1, Drift.e2, Dir.vec] <;> omega

/-- A step raises a level of the ant by at most 1. -/
theorem lev_run_le (d : Drift) : ∀ (j : Nat) (σ : State), d.lev (run j σ).pos ≤ d.lev σ.pos + j
  | 0, σ => by
    show d.lev σ.pos ≤ d.lev σ.pos + ((0 : Nat) : Int)
    omega
  | j + 1, σ => by
    have h1 := lev_run_le d j (step σ)
    have h2 := lev_step_le d σ
    rw [run_succ]
    omega

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {b : Bound} {σ : State} (h : Bnd b σ) : Bnd (b.incl σ.pos (P : Nat)) (run P σ) := by
  intro z hz d
  by_cases hv : ∃ j, j < P ∧ (run j σ).pos = z
  · obtain ⟨j, hj, e⟩ := hv
    have h1 := lev_run_le d j σ
    have h2 := b.lev_le_incl σ.pos (P : Nat) d
    rw [e] at h1
    omega
  · have hc := run_col_of_not_visited P σ z (fun i hi e => hv ⟨i, hi, e⟩)
    rw [hc] at hz
    have h1 := h z hz d
    have h2 := b.le_incl σ.pos (P : Nat) d
    omega
