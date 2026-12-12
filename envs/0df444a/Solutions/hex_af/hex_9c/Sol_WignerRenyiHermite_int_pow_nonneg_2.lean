-- Prove2me | solution 2 for WignerRenyiHermite.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:28:58.426094+00:00
-- url     : https://prove2.me/submissions/0de4ccd1-f952-4d02-b91b-a415b84af0de

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (t : Int) (ht : 0 ≤ t) : ∀ n : Nat, 0 ≤ t ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (solution t ht n) ht
