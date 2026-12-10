-- Prove2me | solution 1 for MainStatements.Tam.Z.log_consts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:43:07.230565+00:00
-- url     : https://prove2.me/submissions/3d0c5a7d-b812-42bb-9044-666ab83b07f5

import Mathlib

theorem solution : 2 * Real.log 15 + 6 * (Real.log 3 + 2 * Real.log 2) ≤ 21 := by
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15:ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 : Real.log 3 ≤ 2 * Real.log 2 + (3/4 - 1) := by
    have : Real.log 3 = Real.log 4 + Real.log (3/4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num)
    linarith
  have h5 : Real.log 5 ≤ 2 * Real.log 2 + (5/4 - 1) := by
    have : Real.log 5 = Real.log 4 + Real.log (5/4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
    linarith
  have := Real.log_two_lt_d9
  rw [h15]; linarith
