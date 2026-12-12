-- Prove2me | solution 1 for QuantumMarginalMonogamy.tsallis2_triangle_from_swap_shadows
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:08:37.908841+00:00
-- url     : https://prove2.me/submissions/3193d7b7-9f78-475d-a7c3-54de4ababa31

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s pA pB pAB : Int)
    (hSub : 0 ≤ s - pA - pB + pAB)
    (hAL1 : 0 ≤ s - pA + pB - pAB)
    (hAL2 : 0 ≤ s + pA - pB - pAB) :
    let S2A := s - pA
    let S2B := s - pB
    let S2AB := s - pAB
    S2AB ≤ S2A + S2B ∧
    S2A - S2B ≤ S2AB ∧
    S2B - S2A ≤ S2AB ∧
    (s - pA) + (s - pB) - (s - pAB) + ((s - pA) + (s - pAB) - (s - pB)) = 2 * S2A := by
  omega
