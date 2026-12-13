-- Prove2me | solution 2 for YM187.cofactor_w3bar_svd_hs_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.374117+00:00
-- url     : https://prove2.me/submissions/3a69d144-0975-47b7-b56c-1f62a7c11d56

import Mathlib
theorem solution (b1 b2 b3 : Nat) :
    let B2 := b1 * b1 + b2 * b2 + b3 * b3
    2 * (b2 * b2 + b3 * b3) ≤ 2 * B2 ∧
    2 * (b1 * b1 + b3 * b3) ≤ 2 * B2 ∧
    2 * (b1 * b1 + b2 * b2) ≤ 2 * B2 ∧
    b1 * b1 ≤ 2 * B2 ∧
    b2 * b2 ≤ 2 * B2 ∧
    b3 * b3 ≤ 2 * B2 ∧
    (2 < 4) := by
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
