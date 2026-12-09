-- Prove2me | solution 1 for BesselWronskianParity.c3_full_Z_reflection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:00:55.329036+00:00
-- url     : https://prove2.me/submissions/dcd07522-21c9-4058-bbfd-f498ef59230e

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (k : Int) :
    -((-1 - k) * ((-1 - k) + 1) * (2 * (-1 - k) + 1)) = k * (k + 1) * (2 * k + 1) := by
  grind
