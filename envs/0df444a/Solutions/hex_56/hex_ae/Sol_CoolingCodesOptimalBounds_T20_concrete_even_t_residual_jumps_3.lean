-- Prove2me | solution 3 for CoolingCodesOptimalBounds.T20_concrete_even_t_residual_jumps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:59.652103+00:00
-- url     : https://prove2.me/submissions/35dba74b-f65f-453b-81c6-fa175edfe4d0

import Mathlib
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds
theorem solution :
    3 * (6 * 5) / 2 = 45 ∧ 6 * 6 < 45 ∧
    3 * (7 * 6) / 2 = 63 ∧ 7 * 7 < 63 ∧
    3 * (8 * 7) / 2 = 84 ∧ 8 * 8 < 84 ∧
    (2 * 2 + 1) * (8 + 2 - 1) = 45 ∧ 2 * 23 ≥ 45 := by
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
