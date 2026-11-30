-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageDensityMarginalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:16:25.649657+00:00
-- url     : https://prove2.me/submissions/dabd8573-b60a-48fe-8e4f-11e6a83faf9b

import Theorems.hex_8e.hex_7e.Thm_Kyprianou_Ch05_stablePositivePowerTailV1
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Integrate stable overshoot density at a fixed undershoot. -/
theorem solution (alpha x y : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hy : 0 < y) (hyx : y < x) :
    (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal
      ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume) =
      ENNReal.ofReal (Real.sin (Real.pi*alpha) / Real.pi *
        (y ^ (-alpha) * (x-y) ^ (alpha-1))) := by
  have hs : 0 ≤ Real.sin (Real.pi*alpha) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha)
      (by nlinarith [Real.pi_pos])).le
  let c := alpha * Real.sin (Real.pi*alpha) / Real.pi * (x-y) ^ (alpha-1)
  have hc : 0 ≤ c := by
    exact mul_nonneg (div_nonneg (mul_nonneg ha.le hs) Real.pi_pos.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hyx.le) _)
  simp_rw [show alpha * Real.sin (Real.pi*alpha) / Real.pi *
    (x-y) ^ (alpha-1) = c from rfl, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (show Measurable (fun u : Real =>
    ENNReal.ofReal ((y+u) ^ (-1-alpha))) by fun_prop),
    Kyprianou.Ch05.stablePositivePowerTailV1 alpha y ha hy,
    ← ENNReal.ofReal_mul hc]
  congr 1
  dsimp [c]
  field_simp [ha.ne', Real.pi_ne_zero]
  <;> ring
