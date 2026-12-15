-- Prove2me | solution 1 for LangtonsAnt.insertionL_highway
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:45.341438+00:00
-- url     : https://prove2.me/submissions/7175d573-a60c-4ca2-b9f1-61b9fac623b7

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_c6.hex_b3.Thm_LangtonsAnt_HighwayCert_pos_eq
import Theorems.hex_dd.hex_f3.Thm_LangtonsAnt_HighwayCert_shift
import Theorems.hex_c1.hex_75.Thm_LangtonsAnt_insertionL
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift
import Theorems.hex_c7.hex_a2.Thm_LangtonsAnt_stack_agree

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

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-! ### The guard and the Insertion Theorem -/

/-- The stack of a guard is stacked. -/
theorem GuardedL.stacked {P : Nat} {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer} {K : Nat}
    (h : GuardedL P σ As₀ τ As K) : Stacked As := by
  induction h with
  | start h => exact h
  | step _ _ ih => exact ih
  | seamUp _ _ _ _ _ _ h _ => exact h
  | seamDown _ _ _ _ _ _ h _ => exact h
  | forward _ _ _ _ _ _ h _ => exact h
  | backward _ _ _ _ _ _ h _ => exact h

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-- **The Insertion Theorem for a stack, part 2.** If the guard ends in a state `τ` with a
certificate of the Highway Lemma on a region that lies on one side of every seam, the stretched
state follows the run of `τ`, moved by a vector `a`, from the time `k + K` on. The vector `a` is
the one by which the last stack moves the cells of the region; by `mvs_cons` it is the sum of the
vectors `n u` of the layers whose seams are at or below the region. -/
theorem insertionL_pos {P : Nat} (hP : 0 < P) {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer}
    {K : Nat} (h : GuardedL P σ As₀ τ As K) {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q)
    (c : HighwayCert Q w R τ) (hside : Sided R As) :
    ∃ k a, run k σ = τ ∧ (∀ z, R z → mvs As z = z + a) ∧
      ∀ j, (run (k + K + j) (stack As₀ σ)).pos = (run j τ).pos + a := by
  obtain ⟨k, e1, e2⟩ := insertionL hP h
  obtain ⟨a, hmv, hag⟩ := stack_agree (τ := τ) (c.path 0 hQ) h.stacked hside
  refine ⟨k, a, e1, hmv, fun j => ?_⟩
  rw [run_add, e2, (c.shift a).pos_eq hQ hag j, run_shift]
  rfl

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {P : Nat} (hP : 0 < P) {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer}
    {K : Nat} (h : GuardedL P σ As₀ τ As K) {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q)
    (c : HighwayCert Q w R τ) (hside : Sided R As) :
    ∃ T, ∀ j, (run (T + j + Q) (stack As₀ σ)).pos = (run (T + j) (stack As₀ σ)).pos + w := by
  obtain ⟨k, a, _, _, hpos⟩ := insertionL_pos hP h hQ c hside
  refine ⟨k + K, fun j => ?_⟩
  have e : k + K + j + Q = k + K + (j + Q) := by omega
  rw [e, hpos (j + Q), hpos j, c.highway hQ j]
  exact Cell.add_right_comm _ _ _
