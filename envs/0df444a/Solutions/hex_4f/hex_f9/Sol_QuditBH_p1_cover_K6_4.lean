-- Prove2me | solution 4 for QuditBH.p1_cover_K6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:13.297932+00:00
-- url     : https://prove2.me/submissions/72f27f02-dc43-44eb-b6b4-1a3201fdf8fa

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                 (0, 1), (2, 1), (2, 3), (2, 5), (3, 1), (3, 2)]
    gens.length = 12 ∧ coversAll 6 gens = true := by
  first | rfl | decide
