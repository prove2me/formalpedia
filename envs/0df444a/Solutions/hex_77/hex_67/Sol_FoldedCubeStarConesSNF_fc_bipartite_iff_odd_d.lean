-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bipartite_iff_odd_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:17:32.12803+00:00
-- url     : https://prove2.me/submissions/ee71ec68-58be-47a7-8a1c-4a108f7a2add

import Mathlib.Tactic

theorem solution (d : Nat) : (d % 2 = 1) ↔ ((d + 1) % 2 = 0) := by omega
