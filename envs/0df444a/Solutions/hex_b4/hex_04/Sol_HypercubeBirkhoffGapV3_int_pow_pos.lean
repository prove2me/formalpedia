-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:30:08.266583+00:00
-- url     : https://prove2.me/submissions/5093925b-1669-418a-a0e3-8b7ae216c898

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih hx

