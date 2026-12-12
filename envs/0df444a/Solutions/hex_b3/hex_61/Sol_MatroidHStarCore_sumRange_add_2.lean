-- Prove2me | solution 2 for MatroidHStarCore.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:36:01.698133+00:00
-- url     : https://prove2.me/submissions/d5778302-a0fd-42eb-94f2-d6c804085159

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih]; omega
