-- Prove2me | solution 1 for OV96.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:12:59.842787+00:00
-- url     : https://prove2.me/submissions/10419164-0b1e-469a-aeff-12248e897f85

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
