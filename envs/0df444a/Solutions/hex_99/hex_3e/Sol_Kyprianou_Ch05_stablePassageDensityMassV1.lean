-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageDensityMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:16:29.742158+00:00
-- url     : https://prove2.me/submissions/3cf4c33a-bcfc-4b86-b7d2-f3abc3981a17

import Theorems.hex_7d.hex_e8.Thm_Kyprianou_Ch05_stablePassageDensityMarginalV1
import Theorems.hex_72.hex_d0.Thm_Kyprianou_Ch05_stableBetaDilationV1
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The stable joint passage density has total mass one. -/
theorem solution (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) :
    (∫⁻ u in Ioi (0 : Real), ∫⁻ y in Ioc (0 : Real) x,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume ∂volume) = 1 := by
  let k : Real × Real → ENNReal := fun p => ENNReal.ofReal
    ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
      (x-p.2) ^ (alpha-1) * (p.2+p.1) ^ (-1-alpha))
  have hk : Measurable k := by fun_prop
  change (∫⁻ u in Ioi (0 : Real), ∫⁻ y in Ioc (0 : Real) x, k (u,y)) = _
  simp_rw [← restrict_Ioo_eq_restrict_Ioc]
  rw [← lintegral_prod k hk.aemeasurable, lintegral_prod_symm' k hk]
  have he : (∫⁻ y in Ioo (0 : Real) x, ∫⁻ u in Ioi (0 : Real), k (u,y)) =
    ∫⁻ y in Ioo (0 : Real) x, ENNReal.ofReal
      (Real.sin (Real.pi*alpha) / Real.pi * (y ^ (-alpha) * (x-y) ^ (alpha-1))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    exact Kyprianou.Ch05.stablePassageDensityMarginalV1 alpha x y ha hb hy.1 hy.2
  rw [he]
  have hs : 0 < Real.sin (Real.pi*alpha) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha)
      (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ Real.sin (Real.pi*alpha) / Real.pi :=
    div_nonneg hs.le Real.pi_pos.le
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (show Measurable (fun y : Real =>
    ENNReal.ofReal (y ^ (-alpha) * (x-y) ^ (alpha-1))) by fun_prop),
    Kyprianou.Ch05.stableBetaDilationV1 alpha x ha hb hx,
    ← ENNReal.ofReal_mul hc, mul_comm (Real.Gamma (1-alpha)),
    Real.Gamma_mul_Gamma_one_sub]
  rw [show Real.sin (Real.pi*alpha)/Real.pi *
    (Real.pi/Real.sin (Real.pi*alpha)) = 1 by field_simp [hs.ne', Real.pi_ne_zero],
    ENNReal.ofReal_one]
