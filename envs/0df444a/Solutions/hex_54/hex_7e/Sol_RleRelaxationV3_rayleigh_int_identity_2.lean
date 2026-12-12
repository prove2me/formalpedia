-- Prove2me | solution 2 for RleRelaxationV3.rayleigh_int_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:01:50.501187+00:00
-- url     : https://prove2.me/submissions/1355ef5f-9525-4409-a55b-a92a3e6819ab

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (x1 x2 x3 D : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D) :
    3 * (1156 * (25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1)) -
         225 * (25 * (D * D))) =
    27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
  have hsum2 : 1156 * ((x1 + x2 + x3) * (x1 + x2 + x3)) = 625 * (D * D) := by
    have := congrArg (fun t => t * t) hsum
    grind
  grind
