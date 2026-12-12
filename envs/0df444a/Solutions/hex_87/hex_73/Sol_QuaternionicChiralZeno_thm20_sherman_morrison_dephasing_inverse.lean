-- Prove2me | solution 1 for QuaternionicChiralZeno.thm20_sherman_morrison_dephasing_inverse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:57:35.213575+00:00
-- url     : https://prove2.me/submissions/6b637b0a-2dd2-4b9a-9eb1-5f416e1fed26

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (N : Int) :
    -- Diagonal entry: 4*(N+1) + (N-2)*(-1) = 3*(N+2)
    -- Off-diagonal entry: 4*(-1) + 1*(N+1) + (N-3)*(-1) = 0
    (4 * (N + 1) - (N - 2) = 3 * (N + 2)) ∧
    (-4 + (N + 1) - (N - 3) = 0) := by
  refine ⟨by grind, by grind⟩
