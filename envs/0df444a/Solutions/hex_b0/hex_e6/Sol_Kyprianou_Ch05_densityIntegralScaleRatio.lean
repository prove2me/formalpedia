-- Prove2me | solution 1 for Kyprianou.Ch05.densityIntegralScaleRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:46.53081+00:00
-- url     : https://prove2.me/submissions/9f53a72c-17c7-4bb7-a508-6a29cf983462

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set
set_option autoImplicit false

/-- Rescale the normalised density integral to the unit interval. -/
theorem solution (u : Real → Real) (x : Real) (hx : 0 < x) (hu : 0 < u x) :
    (∫ t in Ioc (0 : Real) x, u t)/(x*u x) =
      ∫ y in Ioc (0 : Real) 1, u (x*y)/u x := by
  rw [integral_div]
  have hscale : (∫ y in Ioc (0 : Real) 1, u (x*y)) =
      x⁻¹ * ∫ t in Ioc (0 : Real) x, u t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:Real) ≤ 1)]
    rw [← intervalIntegral.integral_of_le hx.le]
    simpa [smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (f := u) (a := 0) (b := 1) hx.ne')
  rw [hscale]
  field_simp [hx.ne',hu.ne']
