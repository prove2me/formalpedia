-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:54:12.302346+00:00
-- url     : https://prove2.me/submissions/9d8c3542-2cbd-46e4-8345-fd54b0e98cf7

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (x : Int) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by
  exact (Int.pow_add x m n).symm
