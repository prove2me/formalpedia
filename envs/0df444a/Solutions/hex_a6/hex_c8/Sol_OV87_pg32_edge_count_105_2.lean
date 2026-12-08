-- Prove2me | solution 2 for OV87.pg32_edge_count_105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:50:16.673129+00:00
-- url     : https://prove2.me/submissions/715ef47b-681c-4fdb-a2e9-c0bcb7e48625

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0 = 105 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
