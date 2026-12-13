-- Prove2me | solution 2 for UnitaryCayleySNFCore.t06_2p_crown_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.92974+00:00
-- url     : https://prove2.me/submissions/38da2505-261a-475b-9d70-c82e0665ac8f

import Mathlib
theorem solution :
    2 + 3 + 1 + 4 = 10 ∧ 6 * (5 - 4) = 6 ∧
    2 + 4 + 2 + 6 = 14 ∧ 2 * (7 - 4) = 6 ∧
    2 + 9 + 1 + 10 = 22 ∧ 6 * (11 - 4) = 42 ∧
    2 + 10 + 1 + 1 + 12 = 26 ∧ 2 * (13 - 4) = 18 := by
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
