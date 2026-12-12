-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:55:29.71402+00:00
-- url     : https://prove2.me/submissions/61cbdffb-6a0b-4691-b1da-19bd7311bd59

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (x y : Int) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    ac_rfl
