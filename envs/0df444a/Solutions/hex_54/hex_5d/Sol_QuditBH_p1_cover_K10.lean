-- Prove2me | solution 1 for QuditBH.p1_cover_K10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:06.400345+00:00
-- url     : https://prove2.me/submissions/b6b5843f-d391-4f80-a85c-b44b2ead2876

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
                 (0, 1), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (5, 1), (5, 2)]
    gens.length = 18 ∧ coversAll 10 gens = true := by
  decide +kernel
