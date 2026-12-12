-- Prove2me | solution 1 for WignerRenyiHermite.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:22:46.4768+00:00
-- url     : https://prove2.me/submissions/756a3761-cd23-4891-9604-5ff72b180565

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (t : Int) (ht : 0 ≤ t) : ∀ n : Nat, 0 ≤ t ^ n := by
  intro n
  induction n with
  | zero => rw [Int.pow_zero]; omega
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ht
