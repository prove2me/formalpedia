-- Prove2me | solution 2 for BarnardSteinerbergerSharp.burchard_midpoint_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.835449+00:00
-- url     : https://prove2.me/submissions/2b6cd4ed-f2db-4a46-a5b8-3e717fe93a2e

import Mathlib
theorem solution (W Lmax l2 : Int)
    (hL : W < Lmax) (hL2 : Lmax < 2 * W) (hl2_pos : 0 < l2) (hl2_le : l2 ≤ Lmax) :
    let m := if Lmax ≤ W + l2 then Lmax else W + l2
    2 * W < W + m ∧ W + m < 2 * (W + l2) ∧ 2 * l2 < (W + m) + 2 * W := by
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
