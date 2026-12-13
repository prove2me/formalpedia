-- Prove2me | solution 2 for YM186.wv16_multistar_anchor_partition_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.260147+00:00
-- url     : https://prove2.me/submissions/c5c1b689-d211-4eb9-896f-e10b92ec40cd

import Mathlib
theorem solution :
    (64 * 3 + 96 * 2 + 64 * 1 = 448) ∧
    (32 * 14 = 448) ∧
    (64 = 8 * 8) ∧
    (64 = 16 * 4) ∧
    (96 = 16 * 6) ∧
    (4 * 3 + 6 * 2 + 4 * 1 = 28) ∧
    (4 * 7 = 28) ∧
    (7 + 42 = 49) := by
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
