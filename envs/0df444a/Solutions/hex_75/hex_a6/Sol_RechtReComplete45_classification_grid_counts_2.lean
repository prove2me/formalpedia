-- Prove2me | solution 2 for RechtReComplete45.classification_grid_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:33:06.181957+00:00
-- url     : https://prove2.me/submissions/8d5c5717-50f0-4b58-b0bd-3ff15f9b0b4b

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    ((List.range 5).map (fun i =>
      let m := i + 1
      ((List.range (11 - m)).filter (fun j => rechtReHoldsSmall m (m + j))).length)).sum = 39 := by
  decide
