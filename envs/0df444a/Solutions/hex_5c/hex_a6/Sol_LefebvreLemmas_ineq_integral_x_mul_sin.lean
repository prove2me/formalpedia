-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_x_mul_sin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:04.787706+00:00
-- url     : https://prove2.me/submissions/478ff334-5af4-430e-8e2b-81ee437fa5df

import Mathlib
set_option autoImplicit false
theorem solution : ∫ x in (0 : ℝ)..Real.pi, x * Real.sin x = Real.pi := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi) (f := fun x : ℝ => Real.sin x - x * Real.cos x) (f' := fun x : ℝ => x * Real.sin x) (by
    intro x hx
    convert! (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)) using 1 <;> dsimp <;> ring) (by
    exact (by fun_prop : Continuous (fun x : ℝ => x * Real.sin x)).intervalIntegrable _ _)
  rw [h]
  norm_num <;> ring
