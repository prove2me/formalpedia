-- Prove2me | solution 1 for BraidLogConcavityCore.burau_m1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:07:48.715106+00:00
-- url     : https://prove2.me/submissions/c764dd50-40f4-4ff8-bfe7-8723d7943673

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (x P Q : Int) :
    let d := 1 - x
    let C := 1 - x + x * x
    (1 - d * (P + Q) + C * P * Q + 1) - (1 - d * P) - (1 - d * Q) = C * P * Q := by
  dsimp only
  rw [Int.mul_add]
  omega
