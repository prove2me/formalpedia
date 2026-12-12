-- Prove2me | solution 1 for BesselTuranWronskianV3.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:17:27.170509+00:00
-- url     : https://prove2.me/submissions/1b2cd526-31b3-447f-8af2-ef44d100a265

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => simp only [fact]; exact Nat.mul_pos (by omega) ih
