-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:53:18.050931+00:00
-- url     : https://prove2.me/submissions/524eee50-c084-4e1f-86c3-fee7fc7ea28e

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (x y : Int) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by
  exact Int.mul_pow
