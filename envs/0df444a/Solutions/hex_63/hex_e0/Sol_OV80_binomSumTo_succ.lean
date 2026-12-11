-- Prove2me | solution 1 for OV80.binomSumTo_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:13:57.17017+00:00
-- url     : https://prove2.me/submissions/71c919a4-1b11-4c72-aa4b-77f53915cd5d

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80
theorem solution (n k : Nat) :
    binomSumTo (n + 1) (k + 1) = binomSumTo n k + binomSumTo n (k + 1) := by
  induction k with
  | zero =>
    simp only [binomSumTo, binom]
  | succ k ih =>
    have h1 : binomSumTo (n + 1) (k + 1 + 1) = binomSumTo (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
    have h2 : binomSumTo n (k + 1 + 1) = binomSumTo n (k + 1) + binom n (k + 2) := rfl
    have h3 : binom (n + 1) (k + 2) = binom n (k + 1) + binom n (k + 2) := rfl
    have h4 : binomSumTo n (k + 1) = binomSumTo n k + binom n (k + 1) := rfl
    omega
