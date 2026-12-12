-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:36:06.582307+00:00
-- url     : https://prove2.me/submissions/5128b410-59fb-489d-8359-827e361689ec

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih hx
