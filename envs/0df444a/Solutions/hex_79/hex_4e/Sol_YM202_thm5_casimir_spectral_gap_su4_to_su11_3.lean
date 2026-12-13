-- Prove2me | solution 3 for YM202.thm5_casimir_spectral_gap_su4_to_su11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:47.186063+00:00
-- url     : https://prove2.me/submissions/cc48cd66-b8c2-481f-bb69-38a18dac5a30

import Mathlib
theorem solution :
    (4 * 4 - 1) < 2 * 5 * 2 ∧
    (5 * 5 - 1) < 2 * 6 * 3 ∧
    (6 * 6 - 1) < 2 * 7 * 4 ∧
    (7 * 7 - 1) < 2 * 8 * 5 ∧
    (8 * 8 - 1) < 2 * 9 * 6 ∧
    (9 * 9 - 1) < 2 * 10 * 7 ∧
    (10 * 10 - 1) < 2 * 11 * 8 ∧
    (11 * 11 - 1) < 2 * 12 * 9 := by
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
