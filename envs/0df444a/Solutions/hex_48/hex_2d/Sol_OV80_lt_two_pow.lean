-- Prove2me | solution 1 for OV80.lt_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:16:53.606959+00:00
-- url     : https://prove2.me/submissions/124f011e-9e12-4b4c-87a0-770f0ca6c10a

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
