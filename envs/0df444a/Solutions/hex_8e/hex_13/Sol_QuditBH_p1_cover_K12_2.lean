-- Prove2me | solution 2 for QuditBH.p1_cover_K12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:08:13.71487+00:00
-- url     : https://prove2.me/submissions/1cc4ea9a-be7f-4105-b90d-4fa2f7e499bd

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
  decide
