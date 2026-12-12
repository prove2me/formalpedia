-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_pell_conic_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:17:51.760588+00:00
-- url     : https://prove2.me/submissions/a1a1576c-a7af-441b-ab3b-c5054d55b6c7

import Mathlib.Tactic

theorem solution (m : Nat) :
    5 * ((m + 6) * (m + 6) - 16) = 5 * (m + 2) * (m + 10) ∧
    (5 * m + 6) * (7 * m + 2) = 35 * (m * m) + 52 * m + 12 := by
  constructor
  · have : (m + 6) * (m + 6) = (m + 2) * (m + 10) + 16 := by ring
    rw [this, Nat.add_sub_cancel]; ring
  · ring
