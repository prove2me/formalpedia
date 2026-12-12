-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:58:15.66675+00:00
-- url     : https://prove2.me/submissions/ed632df1-c728-422e-b58f-633016bda5db

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (x : Int) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, ← Int.mul_assoc, ih, Nat.add_succ, Int.pow_succ]
