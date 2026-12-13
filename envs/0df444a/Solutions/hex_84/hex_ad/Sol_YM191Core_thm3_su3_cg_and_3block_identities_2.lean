-- Prove2me | solution 2 for YM191Core.thm3_su3_cg_and_3block_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.408696+00:00
-- url     : https://prove2.me/submissions/b92e14ee-e2e6-4446-bc4f-9c804a55386a

import Mathlib
theorem solution :
    (3 * 6 = 8 + 10) ∧
    (3 * 6 = 3 + 15) ∧
    (3 * 8 = 3 + 6 + 15) ∧
    (16 + 15 = 31) ∧
    (16 * 15 - 96 = 144) ∧
    (1 + 4 * 96 = 385) ∧
    (6 * 3 + 6 * 2 = 30) ∧
    (6 * 3 + 20 = 38) := by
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
