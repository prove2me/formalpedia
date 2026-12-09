-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sumShiftSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:06:37.6596+00:00
-- url     : https://prove2.me/submissions/77ce8c92-72b7-4f28-9ff4-d3f2685998a7

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_9c.hex_bc.Thm_OpenAISunflowersSharpExt_sq_sub_int

open OpenAISunflowersSharpExt

theorem solution (v1 : Int) (vs : List Int) :
    sumShiftSqInt v1 vs = sumSqInt vs - 2 * v1 * sumInt vs + (vs.length : Int) * (v1 * v1) := by
  induction vs with
  | nil =>
    change 0 = 0 - 2 * v1 * 0 + (0 : Int) * (v1 * v1)
    rw [Int.mul_zero, Int.zero_mul]; rfl
  | cons x xs ih =>
    change (x - v1) * (x - v1) + sumShiftSqInt v1 xs
      = (x * x + sumSqInt xs) - 2 * v1 * (x + sumInt xs) + ((xs.length + 1 : Nat) : Int) * (v1 * v1)
    have hsq : (x - v1) * (x - v1) = x * x - 2 * v1 * x + v1 * v1 := by
      rw [sq_sub_int x v1, Int.mul_assoc 2 v1 x, Int.mul_comm v1 x]
    have hlen : ((xs.length + 1 : Nat) : Int) * (v1 * v1)
        = (xs.length : Int) * (v1 * v1) + v1 * v1 := by
      rw [Int.natCast_add, Int.add_mul]
      change (xs.length : Int) * (v1 * v1) + 1 * (v1 * v1) = _
      rw [Int.one_mul]
    rw [ih, hsq, hlen, Int.mul_add (2 * v1) x (sumInt xs)]
    omega
