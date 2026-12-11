-- Prove2me | solution 1 for ReinhartNDL.sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:37:21.85949+00:00
-- url     : https://prove2.me/submissions/9e98ea69-4dfb-4bde-9861-1fa8b5d54f9f

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega
