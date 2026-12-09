-- Prove2me | solution 1 for BesselWronskianParity.c3_full_Z_vanishes_zero_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:00:43.474259+00:00
-- url     : https://prove2.me/submissions/f740a16c-c08b-4cf4-8295-85ebacc814e0

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution :
    (0 : Int) * (0 + 1) * (2 * 0 + 1) = 0 ∧ (-1 : Int) * (-1 + 1) * (2 * (-1) + 1) = 0 := by
  decide
