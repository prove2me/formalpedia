-- Prove2me | solution 2 for YM228.global_bz_kappa_and_schur_det_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.992861+00:00
-- url     : https://prove2.me/submissions/9f102b12-5c65-4084-a6b8-08bcb1f86996

import Mathlib
theorem solution :
    (16 / 2 : Nat) = 8 ∧
    (8 * 3 = 3 * 8) ∧
    (4 ^ 4 * 8 ^ 6 * 12 ^ 4 * 16 : Nat) = 2 ^ 38 * 3 ^ 4 ∧
    (4 ^ 12 * 2 ^ 6 * 16 ^ 3 * 2 : Nat) = 2 ^ 43 := by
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
