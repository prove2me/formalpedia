-- Prove2me | solution 1 for PNPMission.hastad_gap_decides
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:35:09.230054+00:00
-- url     : https://prove2.me/submissions/5b39ffe6-8e80-4148-afc2-d471cb0cda28

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem solution (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) := by
  have h1 : 0 < 1 - ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hr h1.le]
