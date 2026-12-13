-- Prove2me | solution 3 for YM170.thm21_factorized_cartan_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.369962+00:00
-- url     : https://prove2.me/submissions/fdd4548e-e18a-4da9-adbb-89be9ab3e8dd

import Mathlib
theorem solution :
    Nat.beq (105 * 24 * 120) (3 * 4 * 5 * 6 * 4 * 5 * 6 * 7) = true ∧
    Nat.beq (1764 * 1) (42 * 42) = true ∧
    Nat.beq (6 * 12) (70 + 2) = true ∧
    Nat.beq (2 * 2 * (8 - 4)) (8 * 2) = true ∧
    Nat.beq (105 + 120) (15 * 15) = true ∧
    Nat.beq (1764 + 3136) (70 * 70) = true := by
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
