-- Prove2me | solution 2 for NeighbourlySimplicesUniqueness.conditional_three_quarters_dual_lp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:07.39011+00:00
-- url     : https://prove2.me/submissions/9c038dc4-f8a0-4fb4-99bf-7691c416ad8a

import Mathlib
theorem solution
    (r r2 n Delta : Int)
    (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hmaster : 24 * n + 180 * r - 108 * r2 ≤ 72 * Delta) :
    n < 3 * Delta := by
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
