-- Prove2me | solution 1 for QuaternionicChiralZeno.thm21_universal_zeno_penalty_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:57:51.983634+00:00
-- url     : https://prove2.me/submissions/42134dab-02d0-4311-8ea3-2a94f69786da

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (N Q S2 : Int) :
    (N + 2) * (Q + (N + 1) * S2) - N * N * S2 = (N + 2) * Q + (3 * N + 2) * S2 := by
  grind
