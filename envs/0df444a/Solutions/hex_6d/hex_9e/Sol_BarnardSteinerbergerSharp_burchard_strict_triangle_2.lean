-- Prove2me | solution 2 for BarnardSteinerbergerSharp.burchard_strict_triangle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.055151+00:00
-- url     : https://prove2.me/submissions/94f52133-a103-400b-a6f4-1e905724e53a

import Mathlib
theorem solution (W l1 l2 : Int)
    (hl1_gt_W : W < l1) (hl1_lt_sum : l1 < W + l2)
    (hl2_lt_sum : l2 < l1 + W) (_hl2_pos : 0 < l2) :
    W < l1 + l2 ∧ l2 < l1 + W ∧ l1 < l2 + W := by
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
