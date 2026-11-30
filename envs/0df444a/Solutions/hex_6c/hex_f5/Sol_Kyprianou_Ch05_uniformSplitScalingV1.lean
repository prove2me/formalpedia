-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitScalingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:56:19.526535+00:00
-- url     : https://prove2.me/submissions/56ee8008-e718-460a-ad99-f7e509d0bd58

import Mathlib
open MeasureTheory Set
set_option autoImplicit false
/-- The uniform split is the positive linear change of variable y = rv. -/
theorem solution
    (f : Real × Real → Real) (v : Real) (hv : 0 < v) :
    (∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) =
      v⁻¹ * (∫ y in Icc (0 : Real) v, f (v-y,y) ∂volume) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : Real) ≤ 1),
    ← intervalIntegral.integral_of_le hv.le]
  have he : (fun r : Real => f ((1-r)*v,r*v)) =
      fun r => f (v-r*v,r*v) := by
    funext r
    congr 2
    ring
  rw [he]
  simpa [smul_eq_mul] using
    (intervalIntegral.integral_comp_mul_right
      (a := (0 : Real)) (b := 1) (c := v)
      (fun y : Real => f (v-y,y)) hv.ne')
