-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:54:45.197006+00:00
-- url     : https://prove2.me/submissions/66f875fc-dba8-4bb6-8894-a7d685d4a1e9

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {a : Int} (h : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (solution h k) h
