-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t01_cyclotomic_adj_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:01:03.605415+00:00
-- url     : https://prove2.me/submissions/68bf819a-7fba-4d98-ba20-81021ca92c56

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (x : Int) :
    (x^2 + x + 1) * (x^4 - x^3 + x^2 - x + 1) = x^6 + x^4 - x^3 + x^2 + 1 := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.pow_succ, Int.mul_assoc]
  omega
