-- Prove2me | solution 2 for OV96.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:14:37.176924+00:00
-- url     : https://prove2.me/submissions/67ef05e4-8b90-4c2f-a36a-9fd105215bcf

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp only [Int.pow_zero]; omega
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
