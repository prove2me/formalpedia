-- Prove2me | solution 1 for RleRelaxationV3.rayleigh_int_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:59:18.16805+00:00
-- url     : https://prove2.me/submissions/226aa7c4-24dc-48bb-a992-e7d5d3eec37f

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (x1 x2 x3 D : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D) :
    3 * (1156 * (25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1)) -
         225 * (25 * (D * D))) =
    27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
  have h2 : (25 * D) * (25 * D) = (34 * (x1 + x2 + x3)) * (34 * (x1 + x2 + x3)) := by rw [hsum]
  grind
