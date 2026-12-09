-- Prove2me | solution 1 for BesselWronskianParity.two_mode_perturbation_unit_cubic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:02:49.137589+00:00
-- url     : https://prove2.me/submissions/592fa49b-b809-4875-9747-eeeb1fb56b92

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution :
    - ((1 : Int) * 1 * 1 * 2 - 2 * 2 * 2 * 1) = 6 := by
  decide
