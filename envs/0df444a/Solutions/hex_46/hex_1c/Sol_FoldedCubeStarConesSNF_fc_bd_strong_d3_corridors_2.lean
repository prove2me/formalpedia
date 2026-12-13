-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_bd_strong_d3_corridors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.303873+00:00
-- url     : https://prove2.me/submissions/b118c188-c085-41f2-8d31-b08731616f5f

import Mathlib
theorem solution (m : Nat) (hm : 2 ≤ m) :
    (1 * (23 * m - 36) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 2 * (23 * m - 36)) ∧
    (5 ≤ m → 5 * (7 * m - 12) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 6 * (7 * m - 12)) := by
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
