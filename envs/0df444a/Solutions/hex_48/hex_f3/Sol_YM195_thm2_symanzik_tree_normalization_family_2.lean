-- Prove2me | solution 2 for YM195.thm2_symanzik_tree_normalization_family
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:06.23377+00:00
-- url     : https://prove2.me/submissions/47240d57-a501-49d8-8fe7-d44ee5a078c0

import Mathlib
theorem solution (p r : Nat) :
    (4 * (2 * (p + r) + p) = 4 * (p + r) + 4 * r + 8 * p) ∧
    (6 * (4 * 2) = 6 * 4 + 24 * 1) := by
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
