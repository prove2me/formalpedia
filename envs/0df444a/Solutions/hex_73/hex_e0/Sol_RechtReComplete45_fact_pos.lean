-- Prove2me | solution 1 for RechtReComplete45.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:56:56.111019+00:00
-- url     : https://prove2.me/submissions/5d138553-08bf-4a50-8924-70b382089963

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
open RechtReComplete45

theorem solution (k : Nat) : fact k > 0 := by
  induction k with
  | zero => simp [fact]
  | succ k ih => simp only [fact]; exact Int.mul_pos (by omega) ih
