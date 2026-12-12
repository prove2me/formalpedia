-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:58:27.045174+00:00
-- url     : https://prove2.me/submissions/6afc02a7-4674-4bd2-8a57-005217bdd7dd

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (x y : Int) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    ac_rfl
