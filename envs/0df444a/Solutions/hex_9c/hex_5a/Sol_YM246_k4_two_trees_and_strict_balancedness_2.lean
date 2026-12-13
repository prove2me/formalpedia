-- Prove2me | solution 2 for YM246.k4_two_trees_and_strict_balancedness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.332615+00:00
-- url     : https://prove2.me/submissions/bdf7160d-beba-4b46-be2f-2d076d68d5d8

import Mathlib
import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246
theorem solution :
    -- T1 = {(0,1), (1,2), (2,3)} has mask 1 + 8 + 32 = 41
    -- T2 = {(0,2), (0,3), (1,3)} has mask 2 + 4 + 16 = 22
    (41 + 22 = 63) ∧
    ((41 &&& 22) = 0) ∧
    (subsetEdges 41).length = 3 ∧ graphRank4 (subsetEdges 41) = 3 ∧
    (subsetEdges 22).length = 3 ∧ graphRank4 (subsetEdges 22) = 3 ∧
    allProperBalanced = true := by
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
