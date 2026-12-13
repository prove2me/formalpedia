-- Prove2me | solution 2 for QuantumDivergenceSynchronization.hurwitz_quaternion_involution_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.514862+00:00
-- url     : https://prove2.me/submissions/19d21596-8012-4208-a75a-970396d97b17

import Mathlib
theorem solution (q0 q1 q2 q3 : Int) :
    (q0 + (-q0) + (-q0) + (-q0) = -2 * q0) ∧
    (q1 + (-q1) + q1 + q1 = 2 * q1) ∧
    (q2 + q2 + (-q2) + q2 = 2 * q2) ∧
    (q3 + q3 + q3 + (-q3) = 2 * q3) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
