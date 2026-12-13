-- Prove2me | solution 2 for Conway99Terwilliger.subconstituent_a2_traces
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:11.980488+00:00
-- url     : https://prove2.me/submissions/c870ba56-6fd4-4df9-8b7f-a457ac1c3e90

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    (12 : Int)^1 + 6 * (-2)^1 + 40 * 3^1 + 30 * (-4)^1 = 0 ∧
    (12 : Int)^2 + 6 * (-2)^2 + 40 * 3^2 + 30 * (-4)^2 = 1008 ∧
    (12 : Int)^3 + 6 * (-2)^3 + 40 * 3^3 + 30 * (-4)^3 = 840 ∧
    (12 : Int)^4 + 6 * (-2)^4 + 40 * 3^4 + 30 * (-4)^4 = 31752 ∧
    (12 : Int)^5 + 6 * (-2)^5 + 40 * 3^5 + 30 * (-4)^5 = 227640 ∧
    (12 : Int)^6 + 6 * (-2)^6 + 40 * 3^6 + 30 * (-4)^6 = 3138408 ∧
    (12 : Int)^7 + 6 * (-2)^7 + 40 * 3^7 + 30 * (-4)^7 = 35427000 := by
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
