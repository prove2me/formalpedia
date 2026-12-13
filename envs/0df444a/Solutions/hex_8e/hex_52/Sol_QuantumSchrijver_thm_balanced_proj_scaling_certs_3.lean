-- Prove2me | solution 3 for QuantumSchrijver.thm_balanced_proj_scaling_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:07.334763+00:00
-- url     : https://prove2.me/submissions/96294e87-b716-4e2b-878d-26dca2806c22

import Mathlib
theorem solution :
    ((2 - 1)^1 = 1 ∧ 2^1 = 2) ∧
    ((3 - 1)^2 = 4 ∧ 3^2 = 9) ∧
    ((4 - 1)^3 = 27 ∧ 4^3 = 64) ∧
    ((5 - 1)^4 = 256 ∧ 5^4 = 625) := by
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
