-- Prove2me | solution 1 for MatroidHStarCore.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:35:15.021382+00:00
-- url     : https://prove2.me/submissions/e5a01e81-c7f0-41a7-acc2-973c8ba5f7f8

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange]; rw [ih]; omega
