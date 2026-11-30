-- Prove2me | solution 1 for Kyprianou.Ch05.limitingJumpMeasureMassSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:50:43.381657+00:00
-- url     : https://prove2.me/submissions/032e6452-e7d0-4d86-bcf9-cd550bca74e8

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Swap the product coordinates and integrate the spatial interval length. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi] :
    let J := Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2})
    J univ = (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) ∧
    J (Ioi (0 : Real) ×ˢ Ioi (0 : Real))ᶜ = 0 := by
  classical
  let C : Set (Real × Real) := {p | 0 < p.1 ∧ p.1 < p.2}
  let T : Real × Real → Real × Real := fun p => (p.2-p.1,p.1)
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hT : Measurable T := by dsimp [T]; fun_prop
  change (Measure.map T ((volume.prod Pi).restrict C)) univ = _ ∧
    (Measure.map T ((volume.prod Pi).restrict C)) (Ioi 0 ×ˢ Ioi 0)ᶜ = 0
  constructor
  · rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, ← Measure.prod_swap (μ := Pi) (ν := volume),
      Measure.map_apply measurable_swap hC]
    have hS : MeasurableSet (Prod.swap ⁻¹' C) := measurable_swap hC
    rw [Measure.prod_apply hS]
    have he (v : Real) : Prod.mk v ⁻¹' (Prod.swap ⁻¹' C) = Ioo 0 v := rfl
    simp only [he,Real.volume_Ioo,sub_zero]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro v
    by_cases hv : 0 < v
    · simp [hv]
    · simp [hv,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hv)]
  · rw [Measure.map_apply hT (measurableSet_Ioi.prod measurableSet_Ioi).compl,
      Measure.restrict_apply (hT (measurableSet_Ioi.prod measurableSet_Ioi).compl)]
    have he : T ⁻¹' (Ioi 0 ×ˢ Ioi 0)ᶜ ∩ C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.1 ⟨sub_pos.mpr hp.2.2,hp.2.1⟩
    rw [he,measure_empty]
