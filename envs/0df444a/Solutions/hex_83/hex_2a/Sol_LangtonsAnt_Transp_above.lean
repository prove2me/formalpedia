-- Prove2me | solution 1 for LangtonsAnt.Transp.above
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:59.746782+00:00
-- url     : https://prove2.me/submissions/6e05b4b9-fb3c-451f-a8b3-9ba6cd259a32

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_60.hex_46.Thm_LangtonsAnt_shiftCount_spec

/-
The Insertion Theorem for any number of stretches.

`Stretch.lean` proves the Insertion Theorem for one stretch and for two stretches that are
perpendicular or lie along the same leveling. Here the number of stretches is arbitrary, and two
of them may also have opposite directions.

A *layer* is a stretch: a leveling, a seam and a number of periods. A *stack* is a list of layers;
`stack As σ` applies them to the state `σ`, the last layer of the list first, so that the first
layer of the list is the outermost one.

The three mutual positions of two stretches (perpendicular, the same direction, opposite
directions) enter through one notion. A layer `A` is *transparent* for the levels `[lo, hi)` of a
leveling `L` (`Transp L lo hi A`) if, as far as these levels are concerned, the stretch `A` does
nothing: it keeps the `L`-levels of the cells there, commutes there with the translation by the
vector of `L`, and moves no cell across the two ends of the interval. A stack is `Stacked` if
every layer is transparent, on the four levels under the seam of every layer outside it.

Formalized here:

* `Transp.perp`, `Transp.above`, `Transp.below` : a layer is transparent for a perpendicular
  leveling on all levels, for its own leveling below its seam, and for the opposite leveling
  beyond its seam;
* `run_stack` : a run that crosses no seam commutes with a stacked stack (Lemma 3.2 for stacks);
* `seam_stack`, `CrossForward.through`, `CrossBackward.through` : the hypotheses of Lemmas 3.3 and 3.4
  for one layer survive the layers inside it;
* `GuardedL`, `insertionL` : a guard for a stack, with all hypotheses on the base run, and the
  Insertion Theorem: the run of the stretched state is the base run with the periods of every
  crossing inserted;
* `stack_agree`, `insertionL_pos`, `insertionL_highway` : if the guard ends in a state with a
  certificate of the Highway Lemma on a region that lies on one side of every seam, the stretched
  state is on the same highway, moved by the layers whose seams lie below the region;
* `stack_black_iff` : if the fill periods are white, the black cells of the stretched state are
  the black cells of the state, moved by the layers (the members of a family);
* `GuardedPerp.guardedL`, `GuardedPar.guardedL` : the guards of Theorem 3.8 are guards in the
  present sense, so that theorem is a special case.

As in `Stretch.lean`, nothing depends on the rule of the ant beyond `step`, or on the number 104.

A checker for these guards is in `CheckerMany.lean`, and families with three, four and five
stretches whose guards it has checked are in `FamiliesMany.lean`. The text that goes with this
file is Section 3.8 of `proofs/langtons_ant/two_black_cells.md`.
-/

namespace LangtonsAnt

/-! ### Layers and stacks -/

theorem Layer.mv_high (A : Layer) {z : Cell} (h : A.s ≤ A.L.lev z) : A.mv z = z + Cell.nsmul A.n A.L.u := by
  show (if A.L.lev z < A.s then z else z + Cell.nsmul A.n A.L.u) = z + Cell.nsmul A.n A.L.u
  rw [if_neg (by omega)]

theorem Layer.pl_low (A : Layer) {y : Cell} (h : A.L.lev y < A.s) : A.pl y = y := by
  show y - Cell.nsmul (shiftCount A.s A.n (A.L.lev y)) A.L.u = y
  rw [(shiftCount_spec A.s A.n (A.L.lev y)).1 h, Cell.sub_nsmul_zero]

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-! ### The guard and the Insertion Theorem -/

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {A : Layer} {lo hi : Int} (h1 : lo ≤ hi) (h2 : hi ≤ A.s) : Transp A.L lo hi A := by
  refine ⟨fun z _ hz => ?_, fun z _ hz => ?_, fun p _ hp => ?_, fun p _ hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · rw [A.pl_low (y := z) (by omega)]
  · have e := A.L.lev_sub z
    rw [A.pl_low (y := z) (by omega), A.pl_low (y := z - A.L.u) (by omega)]
  · rw [A.mv_low (z := p) (by omega)]
  · have e := A.L.lev_add p
    rw [A.mv_low (z := p) (by omega), A.mv_low (z := p + A.L.u) (by omega)]
  · rw [A.mv_low (z := p) (by omega)]
    exact hp
  · by_cases hs : A.L.lev p < A.s
    · rw [A.mv_low hs]
      exact hp
    · rw [A.mv_high (by omega), A.L.lev_add_nsmul]
      omega
