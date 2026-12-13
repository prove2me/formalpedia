-- Prove2me | solution 2 for YM190.wv32_universal_cramer_suboptimality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.036476+00:00
-- url     : https://prove2.me/submissions/fbbc183d-5a49-48c9-a214-0a6bb6855b63

import Mathlib
theorem solution (p q D : Nat) (hD : 1 ≤ D) (hfront : 8 * p + 84 * q ≤ D) :
    (16 * 14 + 12 * 2 * 12 = 16 * 32) ∧
    (24 * 14 = 16 * 21) ∧
    (7 * 3 - 4 * 2 = 13) ∧
    (7 * 17 - 4 * 4 = 103) ∧
    (8 * (13 * p + 103 * q) + 11 * D ≤ 24 * D) ∧
    (8 * (13 * p + 103 * q) + 1 ≤ 8 * (3 * D)) := by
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
