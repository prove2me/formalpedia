-- Prove2me | solution 2 for D4SchurTilingDobrushinCerts.schur_isotropy_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.480281+00:00
-- url     : https://prove2.me/submissions/1642032c-18df-4ac2-a240-e08d3bc3cf47

import Mathlib
theorem solution :
    (3 + 1 = 4) ∧
    (4 * 54 = 216) ∧
    (9 - 1 = 8) ∧
    (8 * 27 = 216) ∧
    (3 - 1 = 2) ∧
    (2 * 54 = 108) ∧
    (36 * 2 = 2 * 36) ∧
    (54 * 2 = 3 * 36) := by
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
