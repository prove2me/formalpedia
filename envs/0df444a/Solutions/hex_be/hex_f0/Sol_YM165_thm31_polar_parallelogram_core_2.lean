-- Prove2me | solution 2 for YM165.thm31_polar_parallelogram_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.782492+00:00
-- url     : https://prove2.me/submissions/16148f50-1efe-441c-a110-65fbee7bf6ad

import Mathlib
theorem solution :
    Nat.beq (4 - 1) 3 = true ∧
    Nat.beq (6 - 1) 5 = true ∧
    Nat.beq (8 - 1) 7 = true ∧
    Nat.beq (3 * 3 + 1) 10 = true ∧
    Nat.beq (5 * 5 + 1) 26 = true ∧
    Nat.beq (7 * 7 + 1) 50 = true ∧
    Nat.beq (5 * 5 * 2) 50 = true := by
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
