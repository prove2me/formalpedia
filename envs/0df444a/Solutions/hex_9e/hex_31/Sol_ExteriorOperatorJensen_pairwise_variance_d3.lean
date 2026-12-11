-- Prove2me | solution 1 for ExteriorOperatorJensen.pairwise_variance_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:03:09.863078+00:00
-- url     : https://prove2.me/submissions/1086fd8e-8538-4c5a-8c97-12cd6d8a739c

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

theorem solution (a1 a2 a3 r : Int) (hsum : a1 + a2 + a3 = r) :
    9 * ((a1 - a2) * (a1 - a2) + (a2 - a3) * (a2 - a3) + (a3 - a1) * (a3 - a1))
    = 3 * ((3 * a1 - r) * (3 * a1 - r) + (3 * a2 - r) * (3 * a2 - r) + (3 * a3 - r) * (3 * a3 - r)) := by
  subst hsum
  grind
