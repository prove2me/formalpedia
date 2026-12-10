-- Prove2me | solution 1 for CurvedGaugeTricklingDown.curved_fixed_point_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:08:43.490597+00:00
-- url     : https://prove2.me/submissions/c339b0f7-35a3-41a8-9962-a8f375d21dc1

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D k m : Int) :
    (k + m - D) * m * m + D * D * m - D * D * m = m * m * (k + m - D) := by
  grind
