-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_strong_tail_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.31829+00:00
-- url     : https://prove2.me/submissions/01d84332-4a55-4342-b3d9-be81f4ad324b

import Mathlib
theorem solution (m : Nat) :
    (3 ≤ m → 5 < 8 * m - 15 ∧ (32 * m - 55) = 4 * (8 * m - 15) + 5) ∧
    (5 ≤ m → m < 3 * m - 8 ∧ (14 * m - 32) = 2 * (6 * m - 16) + 2 * m) := by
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
