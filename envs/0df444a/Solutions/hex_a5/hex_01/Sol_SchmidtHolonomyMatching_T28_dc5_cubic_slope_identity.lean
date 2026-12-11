-- Prove2me | solution 1 for SchmidtHolonomyMatching.T28_dc5_cubic_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:34:59.81901+00:00
-- url     : https://prove2.me/submissions/23980118-fdd5-4b84-b728-a5e58c649778

import Mathlib
theorem solution (d : Int) :
    d * (d * d - 3 * d + 3) - 4 * ((d - 1) * (d - 1))
    = d * d * d - 7 * (d * d) + 11 * d - 4 := by
  ring
