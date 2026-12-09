-- Prove2me | solution 1 for SimplicialBrouwer.crossing_root_square_completion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:42:56.876061+00:00
-- url     : https://prove2.me/submissions/2f759b2e-bb12-4326-a9ba-6143b3565113

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r y s k : Int)
    (hroot : 2 * r * (y * y) = 2 * s * y + k * (k - 1)) :
    (2 * r * y - s) * (2 * r * y - s) = s * s + 2 * r * (k * (k - 1)) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have a1 : 2 * r * y * (2 * r * y) = 2 * r * (2 * r * (y * y)) := by
    rw [Int.mul_assoc (2 * r) y (2 * r * y), Int.mul_left_comm y (2 * r) y,
        ← Int.mul_assoc (2 * r) (2 * r) (y * y), Int.mul_assoc (2 * r) (2 * r) (y * y)]
  have a2 : 2 * r * y * s = 2 * r * (s * y) := by
    rw [Int.mul_assoc (2 * r) y s, Int.mul_comm y s]
  have a3 : s * (2 * r * y) = 2 * r * (s * y) := by
    rw [Int.mul_left_comm s (2 * r) y]
  rw [a1, a2, a3, hroot, Int.mul_add]
  have a4 : 2 * r * (2 * s * y) = 2 * (2 * r * (s * y)) := by
    rw [Int.mul_assoc 2 s y, Int.mul_left_comm (2 * r) 2 (s * y)]
  rw [a4]
  omega
