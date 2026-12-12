-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_le_of_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:55:46.289471+00:00
-- url     : https://prove2.me/submissions/2c1aab2d-a630-40ae-9917-a9924a78a684

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_d3.hex_45.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_mono_le

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {a b : Int} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  rcases Int.le_total a b with hab | hba
  · exact hab
  · by_cases hlt : b < a
    · exfalso
      have hba1 : b + 1 ≤ a := hlt
      have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
      have hdiff : (b + 1) ^ 3 - b ^ 3 = 3 * (b * b) + 3 * b + 1 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_one]
        omega
      have hle : (b + 1) ^ 3 ≤ a ^ 3 := int_pow_mono_le (by omega) hba1 3
      omega
    · omega
