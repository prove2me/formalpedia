-- Prove2me | solution 1 for OV87.pg32_edge_count_105
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:29:47.718482+00:00
-- url     : https://prove2.me/submissions/ff97c66c-349a-4969-9f69-1e9b1f8259f4

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0 = 105 := by
  decide
