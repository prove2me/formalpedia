-- Prove2me | solution 3 for Airr_9FWRP4.d4_nested_multiblock_incidence_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.583017+00:00
-- url     : https://prove2.me/submissions/5ebd0af8-d0b6-419e-beb6-5519f0a18384

import Mathlib
theorem solution :
    (512 * 2 = 1024) ∧ (256 * 4 = 1024) ∧ (64 * 16 = 1024) ∧
    (1 + 7 = 8) ∧ (3 + 95 + 7 * 2 = 112) ∧ (8 * 14 + 3 * 2 * 13 = 2 * 95) ∧ (1 * 2 * 14 = 2 * (7 * 2)) ∧
    (2 + 6 = 8) ∧ (8 + 80 + 6 * 4 = 112) ∧ (8 * 14 + 8 * 2 * 13 = 4 * 80) ∧ (2 * 4 * 12 = 4 * (6 * 4)) ∧
    (4 + 4 = 8) ∧ (29 + 47 + 9 * 4 = 112) ∧ (16 * 14 + 12 * 4 * 11 = 16 * 47) ∧ (12 * 4 * 12 = 16 * (9 * 4)) := by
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
