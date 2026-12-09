-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t03_gq_compl_degree_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:46:07.583927+00:00
-- url     : https://prove2.me/submissions/25f52245-d576-42e4-bc4c-9882b354cf11

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) :
    gqOrder s t = 1 + gqDeg s t + gqComplDeg s t := by
  unfold gqOrder gqDeg gqComplDeg
  have h1 : (s + 1) * (s * t + 1) = s * s * t + s * t + s + 1 := by
    calc (s + 1) * (s * t + 1)
        = (s + 1) * (s * t) + (s + 1) * 1 := Nat.mul_add (s + 1) (s * t) 1
      _ = (s * (s * t) + 1 * (s * t)) + (s + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _ = s * s * t + s * t + s + 1 := by
          rw [Nat.one_mul, ← Nat.mul_assoc]; omega
  have h2 : s * (t + 1) = s * t + s := by
    rw [Nat.mul_add, Nat.mul_one]
  omega
