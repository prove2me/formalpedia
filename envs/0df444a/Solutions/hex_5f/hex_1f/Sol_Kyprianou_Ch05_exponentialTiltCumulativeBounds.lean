-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialTiltCumulativeBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:45.894314+00:00
-- url     : https://prove2.me/submissions/a83c40a6-4ff0-4da7-a4a9-0e5100a0fa2d

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Compare the tilted and original cumulative masses. -/
theorem solution (U : Measure Real) (s x : Real) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    let V := U.withDensity (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))
    ENNReal.ofReal (Real.exp (-s*x))*U (Icc 0 x) ≤ V (Icc 0 x) ∧
      V (Icc 0 x) ≤ U (Icc 0 x) := by
  dsimp
  rw [withDensity_apply _ measurableSet_Icc]
  constructor
  · rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hz.2)]
  · calc
      (∫⁻ z in Icc 0 x, ENNReal.ofReal (Real.exp (-s*z)) ∂U)
          ≤ ∫⁻ _ in Icc 0 x, (1 : ENNReal) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs hz.1])
      _ = U (Icc 0 x) := by rw [setLIntegral_const,one_mul]
