-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T16_property_C_symmetric_difference
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:42.012846+00:00
-- url     : https://prove2.me/submissions/29ebd32d-fd38-4bb2-8e9c-2a281393f0a7

import Mathlib
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds
theorem solution (w inter : Nat) (hw : 2 ≤ w) (hi : inter ≤ 1) :
    2 * (w - 2) + 1 ≤ 2 * w - 2 * inter := by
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
