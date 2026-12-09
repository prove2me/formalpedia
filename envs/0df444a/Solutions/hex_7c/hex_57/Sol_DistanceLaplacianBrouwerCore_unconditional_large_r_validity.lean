-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.unconditional_large_r_validity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:02:40.659964+00:00
-- url     : https://prove2.me/submissions/8046b7df-b060-41fe-a6e4-89db499d6fd6

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (D r : Nat) (h : 3 * D ≤ r + 2) :
    3 * D * r * (r + 1) ≤ r * (r + 1) * (r + 2) := by
  calc 3 * D * r * (r + 1)
      = (3 * D) * (r * (r + 1)) := Nat.mul_assoc _ _ _
    _ ≤ (r + 2) * (r * (r + 1)) := Nat.mul_le_mul_right _ h
    _ = r * (r + 1) * (r + 2) := Nat.mul_comm _ _
