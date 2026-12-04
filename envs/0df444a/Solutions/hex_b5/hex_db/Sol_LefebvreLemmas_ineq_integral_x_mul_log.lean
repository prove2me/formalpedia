-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_x_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:58.252603+00:00
-- url     : https://prove2.me/submissions/97fc3e49-e4e6-48de-a00d-f8be421dbaf2

import Mathlib
set_option autoImplicit false
theorem solution :
    ∫ x in (1 : ℝ)..Real.exp 1, x * Real.log x = (Real.exp 1 ^ 2 + 1) / 4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := (Real.exp 1)) (f := fun x : ℝ => x ^ 2 * Real.log x / 2 - x ^ 2 / 4) (f' := fun x : ℝ => x * Real.log x) (by
    intro x hx
    rw [Set.uIcc_of_le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))] at hx
    have hn : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
    convert! ((((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_log hn)).div_const 2).sub (((hasDerivAt_id x).pow 2).div_const 4) using 1 <;> dsimp <;> field_simp [hn] <;> ring) (by
    apply ContinuousOn.intervalIntegrable_of_Icc (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))
    exact continuousOn_id.mul (Real.continuousOn_log.mono (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1))))
  rw [h]
  norm_num <;> ring
