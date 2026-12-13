-- Prove2me | solution 2 for YM218.star_conflict_clique_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.371647+00:00
-- url     : https://prove2.me/submissions/cc912f36-99c7-460b-a865-f3bb6c2f4cf2

import Mathlib
theorem solution :
    20 + 13 + 11 + 11 + 8 + 7 + 10 + 8 + 7 + 4 + 4 + 10 + 9 + 7 + 5 + 5 + 4 + 5 + 4 + 4 + 4 = 160 ∧
    9 + 6 + 6 + 5 + 5 + 4 + 4 + 6 + 5 + 4 = 54 ∧
    54 * 2 < 160 ∧
    160 * 100 > 54 * 296 := by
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
