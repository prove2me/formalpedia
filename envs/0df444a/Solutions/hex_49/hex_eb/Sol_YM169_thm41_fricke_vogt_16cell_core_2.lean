-- Prove2me | solution 2 for YM169.thm41_fricke_vogt_16cell_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.718468+00:00
-- url     : https://prove2.me/submissions/1068f05f-ae52-4aeb-a10c-3f64b12b3ac4

import Mathlib
theorem solution :
    Nat.beq (16 / 8) 2 = true ∧
    Nat.beq (16 * 4 - 4 * (4 + 4 + 1 - 2)) (9 * 4) = true ∧
    Nat.beq (16 * 16 - 4 * (16 + 16 + 1 + 4)) (27 * 4) = true ∧
    Nat.beq (8 * 3) 24 = true ∧
    Nat.beq (3 * 3) 9 = true := by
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
