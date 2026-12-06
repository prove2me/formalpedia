-- Prove2me | solution 1 for Kyprianou.Ch09.B1.convexOnIciOfMonotoneRightDerivV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:33:33.396206+00:00
-- url     : https://prove2.me/submissions/d41f4261-1586-485b-bcca-dc3551903829

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
open Set MeasureTheory

/-- A continuous function on a closed ray with a nondecreasing finite
right derivative on its interior is convex, including at genuine kinks. -/
theorem solution (a : ℝ) (v D : ℝ → ℝ)
    (hC : ContinuousOn v (Ici a))
    (hD : ∀ x > a, HasDerivWithinAt v (D x) (Ioi x) x)
    (hM : MonotoneOn D (Ici a)) :
    ConvexOn ℝ (Ici a) v := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici a) ?_
  intro x y z hx _ hxy hyz
  have hy : a ≤ y := hx.trans hxy.le
  have hxC : ContinuousOn v (Icc x y) :=
    hC.mono (fun _ hu => hx.trans hu.1)
  have hzC : ContinuousOn v (Icc y z) :=
    hC.mono (fun _ hu => hy.trans hu.1)
  have hL := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    hxy.le hxC
    (fun u hu => hD u (hx.trans_lt hu.1))
    (φ := fun _ => D y) (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
    (fun u hu => hM (hx.trans hu.1.le) hy hu.2.le)
  have hR := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    hyz.le hzC
    (fun u hu => hD u (hy.trans_lt hu.1))
    (φ := fun _ => D y) (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
    (fun u hu => hM hy (hy.trans hu.1.le) hu.1.le)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hL hR
  exact ((div_le_iff₀ (sub_pos.mpr hxy)).2 hL).trans
    ((le_div_iff₀ (sub_pos.mpr hyz)).2 hR)
