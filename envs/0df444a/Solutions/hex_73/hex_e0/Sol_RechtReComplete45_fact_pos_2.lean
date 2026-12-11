-- Prove2me | solution 2 for RechtReComplete45.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:30:34.124044+00:00
-- url     : https://prove2.me/submissions/32688b10-d009-4d7e-a61a-3394ea814bc1

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (k : Nat) : fact k > 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold fact
    have hk : ((k + 1 : Nat) : Int) > 0 := by omega
    exact Int.mul_pos hk ih
