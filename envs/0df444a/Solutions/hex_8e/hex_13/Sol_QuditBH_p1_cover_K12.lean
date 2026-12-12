-- Prove2me | solution 1 for QuditBH.p1_cover_K12
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:03.176235+00:00
-- url     : https://prove2.me/submissions/b24b680b-7eb7-42d0-8a02-91d7595cf5eb

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                 (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
                 (2, 1), (2, 3), (2, 5),
                 (3, 1), (3, 2), (3, 4), (3, 7),
                 (4, 1), (4, 3), (4, 5),
                 (6, 1), (0, 1)]
    gens.length = 24 ∧ coversAll 12 gens = true := by
  decide +kernel
