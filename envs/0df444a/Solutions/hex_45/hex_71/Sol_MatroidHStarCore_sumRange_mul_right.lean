-- Prove2me | solution 1 for MatroidHStarCore.sumRange_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:35:13.407961+00:00
-- url     : https://prove2.me/submissions/79ee89f8-82f5-48da-9d78-7a65f69840cb

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange]; rw [ih]; simp [Int.add_mul, Int.mul_add]
