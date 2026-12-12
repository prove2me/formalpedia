-- Prove2me | solution 1 for BraidLogConcavityCore.m2_plateau_le_sig
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:09:02.375351+00:00
-- url     : https://prove2.me/submissions/422cc4b0-2604-4d2f-a68a-e37157031176

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (p1 p2 q1 q2 : Nat)
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) :
    m2Plateau p1 p2 q1 q2 ≤ natAbsDiff (p1 + p2) (q1 + q2) := by
  unfold m2Plateau natAbsDiff
  dsimp only
  split <;> split <;> omega
