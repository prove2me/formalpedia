-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageInnerTranslationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:55:07.924981+00:00
-- url     : https://prove2.me/submissions/1e8bea7b-1d04-4390-bc47-0d60aaf6065f

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution (g : Real → ENNReal) (hg : Measurable g) (y : Real) (hy : 0 ≤ y)
    (A : Set Real) (hA : MeasurableSet A) (hAs : A ⊆ Ioi 0) :
    (∫⁻ z in Ioi y, (if z-y ∈ A then (1 : ENNReal) else 0)
      ∂((volume.restrict (Ioi 0)).withDensity g)) =
      ∫⁻ u in A, g (u+y) ∂volume := by
  classical
  let C := (fun z : Real => z-y) ⁻¹' A
  have hC : MeasurableSet C := hA.preimage (by fun_prop)
  have hsub : Ioi y ⊆ Ioi (0 : Real) := fun z hz => hy.trans_lt hz
  have hCA : C ⊆ Ioi y := by
    intro z hz
    change y < z
    have h : 0 < z-y := hAs (show z-y ∈ A from hz)
    exact sub_pos.mp h
  have hm : Measurable (fun z : Real => if z-y ∈ A then (1 : ENNReal) else 0) :=
    Measurable.indicator measurable_const hC
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr hsub, lintegral_withDensity_eq_lintegral_mul _ hg hm]
  calc
    _ = ∫⁻ z in Ioi y, C.indicator g z ∂volume := by
      apply lintegral_congr
      intro z
      by_cases hz : z-y ∈ A <;> simp [C, Pi.mul_apply, hz]
    _ = ∫⁻ z in C, g z ∂volume := by
      rw [setLIntegral_indicator hC, inter_eq_left.mpr hCA]
    _ = _ := by
      have hp := measurePreserving_sub_right (volume : Measure Real) y
      rw [← hp.setLIntegral_comp_preimage hA
        (show Measurable (fun u : Real => g (u+y)) by fun_prop)]
      apply lintegral_congr
      intro z
      congr 1
      ring
