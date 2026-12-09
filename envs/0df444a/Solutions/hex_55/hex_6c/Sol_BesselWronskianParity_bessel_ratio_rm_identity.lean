-- Prove2me | solution 1 for BesselWronskianParity.bessel_ratio_rm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:01:18.90912+00:00
-- url     : https://prove2.me/submissions/221cb10f-3b39-4c71-816c-9dfb578fdb91

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (m beta R : Int) :
    (m - 1) * (2 * m + beta * R) * (2 * m + beta * R) + (m + 1) * (beta * R) * (beta * R)
    = m * (2 * (beta * R) * (beta * R) + 4 * (m - 1) * (beta * R) + 4 * m * (m - 1)) := by
  grind
