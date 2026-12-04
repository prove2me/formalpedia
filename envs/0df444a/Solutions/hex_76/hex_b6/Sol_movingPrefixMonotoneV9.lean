-- Prove2me | solution 1 for movingPrefixMonotoneV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:02:11.401163+00:00
-- url     : https://prove2.me/submissions/73016ae9-97f9-4ae1-bf58-142ae965456b

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal) (hMon : ∀ l, Monotone (fun n => r n l)) :
    ∀ w A, MeasurableSet A → Monotone (fun n => (N w).restrict {a | a.1 ≤ r n (L w)} A) := by
  classical
  let I (s : NNReal) : Set (NNReal × E) := {a | a.1 ≤ s}
  have hI (s : NNReal) : MeasurableSet (I s) := measurableSet_le measurable_fst measurable_const
  let E' := NNReal × E
  let cut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (n : Nat) (w : W) :=
    (M w).restrict (I (r n (f w)))
  have hMonCut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (w : W)
      (A : Set E') (hA : MeasurableSet A) : Monotone (fun n => cut f M n w A) := by
    intro i j hij
    change ((M w).restrict (I (r i (f w)))) A ≤ ((M w).restrict (I (r j (f w)))) A
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    exact measure_mono (fun a ha => ⟨ha.1,(show a.1 ≤ r i (f w) from ha.2).trans (hMon _ hij)⟩)
  exact hMonCut L N
