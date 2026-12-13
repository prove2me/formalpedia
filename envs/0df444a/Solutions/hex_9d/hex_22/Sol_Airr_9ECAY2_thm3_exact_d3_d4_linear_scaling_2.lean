-- Prove2me | solution 2 for Airr_9ECAY2.thm3_exact_d3_d4_linear_scaling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.796007+00:00
-- url     : https://prove2.me/submissions/65a1e402-6723-4f6d-a64f-e1c4c74e20c0

import Mathlib
theorem solution :
    (12 * 12 + 24 * 0 = 12 * 12) ∧
    (12 * 12 + 24 * 1 = 14 * 12) ∧
    (12 * 12 + 24 * 2 = 16 * 12) ∧
    (12 * 12 + 24 * 3 = 18 * 12) ∧
    (12 * 12 + 24 * 4 = 20 * 12) ∧
    (4 * 9 + 15 * 0 / 3 = 36) ∧
    (12 * 9 + 15 * 1 = 3 * 41) ∧
    (12 * 9 + 15 * 2 = 6 * 23) ∧
    (12 * 9 + 15 * 3 = 3 * 51) ∧
    (12 * 9 + 15 * 4 = 12 * 14) := by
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
