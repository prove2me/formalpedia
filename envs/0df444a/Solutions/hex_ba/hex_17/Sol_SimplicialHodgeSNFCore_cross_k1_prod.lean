-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k1_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:11:58.795038+00:00
-- url     : https://prove2.me/submissions/ad16c3e2-1e22-49a7-87fe-a1e4e491131d

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (s : Nat) :
    (2 * (2 * s + 2)) * (s * (2 * s + 2) * (2 * s + 4)) =
      (2 * s) * (2 * s + 2) * (2 * s + 2) * (2 * s + 4) := by
  calc (2 * (2 * s + 2)) * (s * (2 * s + 2) * (2 * s + 4))
      = 2 * ((2 * s + 2) * (s * (2 * s + 2) * (2 * s + 4))) := Nat.mul_assoc _ _ _
    _ = 2 * (s * ((2 * s + 2) * ((2 * s + 2) * (2 * s + 4)))) := by
        rw [Nat.mul_assoc s (2 * s + 2) (2 * s + 4), Nat.mul_left_comm (2 * s + 2) s]
    _ = (2 * s) * (2 * s + 2) * (2 * s + 2) * (2 * s + 4) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
