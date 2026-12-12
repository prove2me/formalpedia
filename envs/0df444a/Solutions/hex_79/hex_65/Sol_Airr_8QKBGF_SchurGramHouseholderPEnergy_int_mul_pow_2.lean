-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:55:18.379796+00:00
-- url     : https://prove2.me/submissions/10fa0586-af7f-48b5-aeef-1d0ac4081426

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (x : Int) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, ← Int.mul_assoc, ih, Nat.add_succ, Int.pow_succ]
