-- Prove2me | solution 2 for MatroidHStarCore.sumRange_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:36:29.276902+00:00
-- url     : https://prove2.me/submissions/881c673e-ed6d-45c1-865c-69be4dc1d1e0

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Int.add_mul]
