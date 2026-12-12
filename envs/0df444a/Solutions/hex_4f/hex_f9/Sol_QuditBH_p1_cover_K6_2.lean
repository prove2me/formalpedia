-- Prove2me | solution 2 for QuditBH.p1_cover_K6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:07:17.14113+00:00
-- url     : https://prove2.me/submissions/26d692d5-2067-4657-9e9a-e660c224ea28

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
                 (0, 1), (2, 1), (2, 3), (2, 5), (3, 1), (3, 2)]
    gens.length = 12 ∧ coversAll 6 gens = true := by
  decide
