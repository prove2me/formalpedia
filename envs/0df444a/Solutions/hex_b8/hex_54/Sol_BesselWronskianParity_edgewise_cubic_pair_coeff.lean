-- Prove2me | solution 1 for BesselWronskianParity.edgewise_cubic_pair_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:59:51.844011+00:00
-- url     : https://prove2.me/submissions/c4d4741f-b599-400f-a12e-d47243914fb4

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (m : Int) :
    (m + 1) * (m + 1) * (m + 1) * m - m * m * m * (m + 1)
    = m * (m + 1) * (2 * m + 1) := by
  grind
