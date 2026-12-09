-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t08_signless_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:47:25.523694+00:00
-- url     : https://prove2.me/submissions/adbe47e4-2fdb-409e-81af-c080e85ff5e8

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) (hs : s >= 1) :
    (s * (t + 2) - 1) - (s - 1) * (t + 1) = s + t := by
  have h1 : s * (t + 2) = s * t + 2 * s := by rw [Nat.mul_add, Nat.mul_comm s 2]
  have h2 : (s - 1) * (t + 1) + (t + 1) = s * (t + 1) := by
    have hs1 : s - 1 + 1 = s := by omega
    calc (s - 1) * (t + 1) + (t + 1)
        = (s - 1) * (t + 1) + 1 * (t + 1) := by rw [Nat.one_mul]
      _ = ((s - 1) + 1) * (t + 1) := (Nat.add_mul (s - 1) 1 (t + 1)).symm
      _ = s * (t + 1) := by rw [hs1]
  have h3 : s * (t + 1) = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
  omega
