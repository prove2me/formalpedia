-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_exp_mul_sin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:36.78404+00:00
-- url     : https://prove2.me/submissions/e19dd29c-2eab-410f-8b16-2feae052b6c4

import Mathlib
set_option autoImplicit false
theorem solution :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp x * Real.sin x = (Real.exp (Real.pi / 2) + 1) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (Real.pi / 2)) (f := fun x : ℝ => Real.exp x * (Real.sin x - Real.cos x) / 2) (f' := fun x : ℝ => Real.exp x * Real.sin x) (by
    intro x hx
    convert! ((Real.hasDerivAt_exp x).mul ((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x))).div_const 2 using 1 <;> dsimp <;> ring) (by
    exact (by fun_prop : Continuous (fun x : ℝ => Real.exp x * Real.sin x)).intervalIntegrable _ _)
  rw [h]
  norm_num <;> ring
