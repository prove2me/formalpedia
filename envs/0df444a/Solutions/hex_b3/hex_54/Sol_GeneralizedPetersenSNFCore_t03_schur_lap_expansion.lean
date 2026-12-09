-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t03_schur_lap_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:01:37.179619+00:00
-- url     : https://prove2.me/submissions/888e5880-d229-4e77-b7e0-892283f9f57d

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (x : Int) :
    (3 * x - x^2 - 1) * (3 * x^2 - x^4 - 1) - x^3
      = (x - 1)^2 * (x^4 - x^3 - 5 * x^2 - x + 1) := by
  have h3x : (3 : Int) * x = x + x + x := by omega
  have h3x2 : (3 : Int) * x^2 = x^2 + x^2 + x^2 := by omega
  have h5x2 : (5 : Int) * x^2 = x^2 + x^2 + x^2 + x^2 + x^2 := by omega
  rw [h3x, h3x2, h5x2]
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.pow_succ, Int.mul_assoc]
  omega
