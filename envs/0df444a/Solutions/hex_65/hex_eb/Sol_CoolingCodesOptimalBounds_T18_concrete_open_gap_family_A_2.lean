-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T18_concrete_open_gap_family_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:14.008054+00:00
-- url     : https://prove2.me/submissions/d492d53b-fcca-4515-86bd-c0136b6dfd44

import Mathlib
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds
theorem solution :
    zClosedForm 11 16 = 2 ∧ 11 - 3 ≤ 15 ∧ 15 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 12 18 = 2 ∧ 12 - 3 ≤ 17 ∧ 17 < (12 - 3) * ((12 - 2) / 3) - 1 ∧
    zClosedForm 14 22 = 2 ∧ 14 - 3 ≤ 21 ∧ 21 < (14 - 3) * ((14 - 2) / 3) - 1 ∧
    zClosedForm 14 33 = 3 ∧ 14 - 3 ≤ 32 ∧ 32 < (14 - 3) * ((14 - 2) / 3) - 1 := by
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
