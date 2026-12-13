-- Prove2me | solution 2 for Airr_8SKAEV.f196_concrete_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.264096+00:00
-- url     : https://prove2.me/submissions/7976bec0-9fc5-4e93-91fc-c3a4403ad2f7

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV
theorem solution :
    (9 - 9) / 4 = 0 ∧ (81 - 9) / 4 = 18 ∧ (729 - 9) / 4 = 180 ∧
    (9 * 81 * 81 - 37 * 81 + 36) / 4 = 14022 ∧
    16 + 50 + 14 + 1 = 81 ∧ 50 + 2 * 14 + 3 = 81 ∧
    64 + 602 + 62 + 1 = 729 ∧ 602 + 2 * 62 + 3 = 729 ∧
    52 + 626 + 50 + 1 = 729 ∧ 626 + 2 * 50 + 3 = 729 := by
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
