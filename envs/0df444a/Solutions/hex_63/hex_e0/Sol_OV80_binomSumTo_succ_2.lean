-- Prove2me | solution 2 for OV80.binomSumTo_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:15:34.881803+00:00
-- url     : https://prove2.me/submissions/54c251f0-c2b5-4103-b647-f45c3fba1311

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (n k : Nat) :
    binomSumTo (n + 1) (k + 1) = binomSumTo n k + binomSumTo n (k + 1) := by
  induction k with
  | zero =>
    simp [binomSumTo, binom]
  | succ k ih =>
    change binomSumTo (n + 1) (k + 1) + binom (n + 1) (k + 2) =
      (binomSumTo n k + binom n (k + 1)) + (binomSumTo n (k + 1) + binom n (k + 2))
    rw [ih]
    have hb : binom (n + 1) (k + 2) = binom n (k + 1) + binom n (k + 2) := rfl
    rw [hb]
    omega
