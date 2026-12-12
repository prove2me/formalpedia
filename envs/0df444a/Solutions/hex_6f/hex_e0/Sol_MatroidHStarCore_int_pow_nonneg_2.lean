-- Prove2me | solution 2 for MatroidHStarCore.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:33:53.322557+00:00
-- url     : https://prove2.me/submissions/e3aa0629-6cc5-4b04-83e3-2819407ea7c0

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx
