-- Prove2me | solution 1 for RechtReComplete45.classification_grid_counts
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:42.214953+00:00
-- url     : https://prove2.me/submissions/03e1601a-514f-4fbd-9583-59ce3e7e63f8

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution :
    ((List.range 5).map (fun i =>
      let m := i + 1
      ((List.range (11 - m)).filter (fun j => rechtReHoldsSmall m (m + j))).length)).sum = 39 := by
  decide
