-- Prove2me | solution 1 for QuditBH.p1_cover_K6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:12.52452+00:00
-- url     : https://prove2.me/submissions/a9c72b18-5b87-4286-b640-795861cd37a5

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                 (0, 1), (2, 1), (2, 3), (2, 5), (3, 1), (3, 2)]
    gens.length = 12 ∧ coversAll 6 gens = true := by
  decide +kernel
