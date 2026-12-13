-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:19.247923+00:00
-- url     : https://prove2.me/submissions/9ecfd1cc-d6f1-44f9-a361-627864af0317

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    4 * 999 * 1000 + 1 * 4000 = 4000 * 1000 ∧
    4 * 5013989 * (8 - 3) * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1) =
      (5013989 + 1250171) * (
        8 * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1)
        + 4 * 999 * 8 * (8 - 3) * (3 * 1000 + 8 * 1)
        + 1 * 8 * (8 - 3) * (3 * 4000 + 8 * 999)) ∧
    (465835 : Nat) ^ 20 * 5013989 ^ 11 ≤ 1250171 ^ 11 * (10 ^ 6) ^ 20 ∧
    999 ^ 31 * (10 ^ 6) ^ 20 ≤ 116449 ^ 20 * 4000 ^ 31 ∧
    1 ^ 31 * (10 ^ 6) ^ 20 ≤ 23 ^ 20 * 1000 ^ 31 ∧
    4 * 116449 + 23 < 465835 := by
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
