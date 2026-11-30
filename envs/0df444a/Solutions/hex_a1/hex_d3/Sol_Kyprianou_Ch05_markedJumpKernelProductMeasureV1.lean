-- Prove2me | solution 1 for Kyprianou.Ch05.markedJumpKernelProductMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:03:27.939797+00:00
-- url     : https://prove2.me/submissions/d0cbaebd-8171-44d8-9cb9-55f15d1a964f

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The marked crossing kernel is a pushforward of the restricted product measure. -/
theorem solution (U Pi : Measure Real) [SigmaFinite Pi] (x : Real)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.map (fun p : Real × Real => (p.2-(x-p.1),x-p.1))
      ((U.prod Pi).restrict {p : Real × Real | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}))
      (A ×ˢ B) = jumpPotentialKernel U Pi x A B := by
  classical
  let C : Set (Real × Real) := {p | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}
  let T : Real × Real → Real × Real := fun p => (p.2-(x-p.1),x-p.1)
  have hC : MeasurableSet C := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  have hT : Measurable T := by dsimp [T]; fun_prop
  change (Measure.map T ((U.prod Pi).restrict C)) (A ×ˢ B) = _
  rw [Measure.map_apply hT (hA.prod hB),Measure.restrict_apply (hT (hA.prod hB)),
    Measure.prod_apply ((hT (hA.prod hB)).inter hC)]
  unfold jumpPotentialKernel
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ Icc (0 : Real) x
  · rw [indicator_of_mem hv]
    have hs : Prod.mk v ⁻¹' (T ⁻¹' (A ×ˢ B) ∩ C) =
        {z | z-(x-v) ∈ A ∧ x-v ∈ B} ∩ Ioi (x-v) := by
      ext z
      change ((z-(x-v) ∈ A ∧ x-v ∈ B) ∧ 0 ≤ v ∧ v ≤ x ∧ x < v+z) ↔ _
      constructor
      · intro h
        refine ⟨h.1,?_⟩
        change x-v < z
        linarith [h.2.2.2]
      · intro h
        have hz : x-v < z := h.2
        exact ⟨h.1,hv.1,hv.2,by linarith⟩
    rw [hs]
    let S : Set Real := {z | z-(x-v) ∈ A ∧ x-v ∈ B}
    have hS : MeasurableSet S := (hA.preimage (by fun_prop : Measurable (fun z : Real => z-(x-v)))).inter
      (measurable_const hB)
    have heq : (fun z : Real => if z-(x-v) ∈ A ∧ x-v ∈ B then (1 : ENNReal) else 0) =
        S.indicator (fun _ => (1 : ENNReal)) := by
      funext z
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz,if_pos (show z-(x-v) ∈ A ∧ x-v ∈ B from hz)]
      · rw [indicator_of_notMem hz,if_neg (show ¬ (z-(x-v) ∈ A ∧ x-v ∈ B) from hz)]
    rw [heq,lintegral_indicator_const hS,Measure.restrict_apply hS,one_mul]
  · rw [indicator_of_notMem hv]
    have he : Prod.mk v ⁻¹' (T ⁻¹' (A ×ˢ B) ∩ C) = ∅ := by
      ext z
      constructor
      · intro hz
        exact False.elim (hv ⟨hz.2.1,hz.2.2.1⟩)
      · simp
    rw [he,measure_empty]
