-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t07_laplacian_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:47:08.985587+00:00
-- url     : https://prove2.me/submissions/cb0ec816-0e3c-4dc1-8be2-ac938b410e0f

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) :
    (s + 1) * (t + 1) - (s * t + 1) = s + t := by
  have h : (s + 1) * (t + 1) = s * t + s + t + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  omega
