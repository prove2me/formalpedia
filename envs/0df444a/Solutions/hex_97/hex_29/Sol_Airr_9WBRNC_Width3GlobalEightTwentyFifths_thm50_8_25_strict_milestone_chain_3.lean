-- Prove2me | solution 3 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.218484+00:00
-- url     : https://prove2.me/submissions/bb0e2796-42a8-41f5-8719-1f0ff7dc2c4f

import Mathlib
import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution :
    3 * 1000000 < 11 * 276393 ∧
    276394 * 100000 < 29816 * 1000000 ∧
    29816 * 50000 < 15221 * 100000 ∧
    15221 * 100 < 31 * 50000 ∧
    31 * 19 < 6 * 100 ∧
    6 * 25 < 8 * 19 ∧
    8 * 3 < 25 := by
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
