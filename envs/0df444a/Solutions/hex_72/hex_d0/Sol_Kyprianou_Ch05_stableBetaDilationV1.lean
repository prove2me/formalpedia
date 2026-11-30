-- Prove2me | solution 1 for Kyprianou.Ch05.stableBetaDilationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:17:08.064608+00:00
-- url     : https://prove2.me/submissions/41a43519-a1a7-452f-8d64-a4819e045b91

import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Theorems.hex_9c.hex_07.Thm_Kyprianou_Ch05_stableComplementaryBetaENNRealV1
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Complementary beta power integral at arbitrary level. -/
theorem solution (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) :
    (∫⁻ y in Ioo (0 : Real) x, ENNReal.ofReal (y ^ (-alpha) * (x-y) ^ (alpha-1)) ∂volume) =
      ENNReal.ofReal (Real.Gamma (1-alpha) * Real.Gamma alpha) := by
  let f : Real → ENNReal := fun y => ENNReal.ofReal (y ^ (-alpha) * (x-y) ^ (alpha-1))
  have hf : Measurable f := by fun_prop
  have hp : (fun y : Real => y/x) ⁻¹' Ioo 0 1 = Ioo 0 x := by
    ext y
    simp [div_pos_iff, hx, not_lt_of_gt hx, div_lt_iff₀ hx]
  change (∫⁻ y in Ioo 0 x, f y ∂volume) = _
  rw [← hp, Kyprianou.Ch05.positiveDilationSetLIntegralV1 x hx f hf _ measurableSet_Ioo]
  rw [← lintegral_const_mul _ (show Measurable (fun r => f (x*r)) by fun_prop)]
  rw [← Kyprianou.Ch05.stableComplementaryBetaENNRealV1 alpha ha hb]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  dsimp [f]
  rw [← ENNReal.ofReal_mul hx.le]
  congr 1
  rw [show x-x*r = x*(1-r) by ring,
    Real.mul_rpow hx.le hr.1.le, Real.mul_rpow hx.le (sub_nonneg.mpr hr.2.le)]
  have hpow : x ^ (-alpha) * x ^ (alpha-1) = x⁻¹ := by
    rw [← Real.rpow_add hx, show -alpha+(alpha-1) = -(1 : Real) by ring,
      Real.rpow_neg_one]
  calc
    _ = (x * (x ^ (-alpha) * x ^ (alpha-1))) *
          (r ^ (-alpha) * (1-r) ^ (alpha-1)) := by ring
    _ = _ := by rw [hpow, mul_inv_cancel₀ hx.ne', one_mul]
