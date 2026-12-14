-- Prove2me | solution 4 for QuditBH.p1_cover_K10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:19:00.652698+00:00
-- url     : https://prove2.me/submissions/926abc11-758d-41c6-96fe-e20daa9a4c9a

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
                 (0, 1), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (5, 1), (5, 2)]
    gens.length = 18 ∧ coversAll 10 gens = true := by
  first | rfl | decide
