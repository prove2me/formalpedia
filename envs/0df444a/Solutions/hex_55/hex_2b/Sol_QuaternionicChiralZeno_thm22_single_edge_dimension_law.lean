-- Prove2me | solution 1 for QuaternionicChiralZeno.thm22_single_edge_dimension_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:58:08.711586+00:00
-- url     : https://prove2.me/submissions/c0a96eef-d6bb-4183-8516-f03c2eeba53b

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (N : Int) (hN : 2 ≤ N) :
    ((N + 2) + (3 * N + 2) = 4 * (N + 1)) ∧
    ((N + 1) * (N + 3) < (N + 2) * (N + 2)) ∧
    (3 * (N + 2) ≤ 4 * (N + 1)) ∧
    (3 * (N + 1) < 3 * (N + 2)) := by
  refine ⟨by grind, ?_, by omega, by omega⟩
  have : (N + 2) * (N + 2) - (N + 1) * (N + 3) = 1 := by grind
  omega
