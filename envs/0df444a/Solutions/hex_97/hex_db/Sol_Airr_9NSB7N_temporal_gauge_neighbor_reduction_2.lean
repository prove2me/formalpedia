-- Prove2me | solution 2 for Airr_9NSB7N.temporal_gauge_neighbor_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:38.622812+00:00
-- url     : https://prove2.me/submissions/14982958-1e11-4a04-8fb4-69745fcbc39b

import Mathlib
theorem solution (m : Nat) :
    (6 * m + 2) + 4 = 6 * (m + 1) /\ 6 * m + 2 < 6 * (m + 1) := by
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
