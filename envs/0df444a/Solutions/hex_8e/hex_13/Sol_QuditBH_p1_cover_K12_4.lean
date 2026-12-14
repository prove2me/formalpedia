-- Prove2me | solution 4 for QuditBH.p1_cover_K12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.324783+00:00
-- url     : https://prove2.me/submissions/3bc69fdb-0c35-4e43-996e-7924bdd0601e

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                 (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
                 (2, 1), (2, 3), (2, 5),
                 (3, 1), (3, 2), (3, 4), (3, 7),
                 (4, 1), (4, 3), (4, 5),
                 (6, 1), (0, 1)]
    gens.length = 24 ∧ coversAll 12 gens = true := by
  first | rfl | decide
