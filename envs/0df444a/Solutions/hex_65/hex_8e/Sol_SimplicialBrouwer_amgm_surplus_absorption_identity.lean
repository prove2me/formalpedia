-- Prove2me | solution 1 for SimplicialBrouwer.amgm_surplus_absorption_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:42:06.541614+00:00
-- url     : https://prove2.me/submissions/dfbb297d-4111-43a5-8d9d-c9634a8d891c

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r y s : Int) :
    (r - 1) * (r - 1) * (y * y) + s * s - 2 * (r - 1) * s * y =
      ((r - 1) * y - s) * ((r - 1) * y - s) := by
  have hr : ((r - 1) * y - s) * ((r - 1) * y - s) =
      ((r - 1) * y) * ((r - 1) * y) - ((r - 1) * y) * s - s * ((r - 1) * y) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have a1 : ((r - 1) * y) * ((r - 1) * y) = (r - 1) * (r - 1) * (y * y) := by
    rw [Int.mul_assoc (r - 1) y ((r - 1) * y), Int.mul_left_comm y (r - 1) y,
        ← Int.mul_assoc (r - 1) (r - 1) (y * y)]
  have a2 : ((r - 1) * y) * s = (r - 1) * s * y := by
    rw [Int.mul_assoc (r - 1) y s, Int.mul_comm y s, ← Int.mul_assoc (r - 1) s y]
  have a3 : s * ((r - 1) * y) = (r - 1) * s * y := by
    rw [Int.mul_left_comm s (r - 1) y, ← Int.mul_assoc (r - 1) s y]
  have a4 : 2 * (r - 1) * s * y = 2 * ((r - 1) * s * y) := by
    rw [Int.mul_assoc 2 (r - 1) s, Int.mul_assoc 2 ((r - 1) * s) y]
  rw [hr, a1, a2, a3, a4]
  omega
