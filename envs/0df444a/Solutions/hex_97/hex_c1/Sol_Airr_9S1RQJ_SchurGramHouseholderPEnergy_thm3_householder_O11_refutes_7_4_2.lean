-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:19.861474+00:00
-- url     : https://prove2.me/submissions/1e4c68b6-1930-4401-a2f6-0881dcae25c8

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    9 * 1999 * 2000 + 1 * 18000 = 18000 * 2000 ∧
    4 * 160181941 * (9 - 4) * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1) =
      (160181941 + 17778039) * (
        9 * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1)
        + 9 * 1999 * 9 * (9 - 4) * (4 * 2000 + 9 * 1)
        + 1 * 9 * (9 - 4) * (4 * 18000 + 9 * 1999)) ∧
    (1922882 : Nat) ^ 4 * 160181941 ^ 3 ≤ 17778039 ^ 3 * (10 ^ 7) ^ 4 ∧
    1999 ^ 7 * (10 ^ 7) ^ 4 ≤ 213647 ^ 4 * 18000 ^ 7 ∧
    1 ^ 7 * (10 ^ 7) ^ 4 ≤ 17 ^ 4 * 2000 ^ 7 ∧
    9 * 213647 + 17 < 1922882 := by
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
