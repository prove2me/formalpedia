-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm23_simplex_param_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:28:04.884326+00:00
-- url     : https://prove2.me/submissions/315222d3-ba4a-4cf0-9109-67f577e231c9

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (x y z sal sg : Int)
    (hsum : x + y + z = 1) :
    y * (x + sal * y) + y * (z + sg * (1 - sal) * y) + (1 - sal) * (1 - sg) * (y * y) = y := by
  have h1 : y * (x + sal * y) = y * x + sal * (y * y) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm y sal, Int.mul_assoc]
  have h2 : y * (z + sg * (1 - sal) * y) = y * z + sg * (1 - sal) * (y * y) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm y (sg * (1 - sal)), Int.mul_assoc]
  have h3 : sg * (1 - sal) + (1 - sal) * (1 - sg) = 1 - sal := by
    rw [Int.mul_comm sg (1 - sal), ← Int.mul_add (1 - sal) sg (1 - sg)]
    have hs : sg + (1 - sg) = 1 := by omega
    rw [hs, Int.mul_one]
  rw [h1, h2]
  have h4 : sal * (y * y) + sg * (1 - sal) * (y * y) + (1 - sal) * (1 - sg) * (y * y)
      = (sal + (sg * (1 - sal) + (1 - sal) * (1 - sg))) * (y * y) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
  have h5 : y * x + sal * (y * y) + (y * z + sg * (1 - sal) * (y * y)) + (1 - sal) * (1 - sg) * (y * y)
      = (y * x + y * z) + (sal * (y * y) + sg * (1 - sal) * (y * y) + (1 - sal) * (1 - sg) * (y * y)) := by omega
  rw [h5, h4, h3]
  have h6 : sal + (1 - sal) = 1 := by omega
  rw [h6, Int.one_mul]
  have h7 : y * x + y * z + y * y = y * (x + y + z) := by
    rw [Int.mul_add, Int.mul_add]; omega
  rw [h7, hsum, Int.mul_one]
