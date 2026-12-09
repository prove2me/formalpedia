-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t01_gq_vertex_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:45:34.473853+00:00
-- url     : https://prove2.me/submissions/6cf60880-9317-437d-a214-1fc0e4f68ffe

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    gqOrder 2 2 = 15 ∧ gqDeg 2 2 = 6 ∧
    gqOrder 2 4 = 27 ∧ gqDeg 2 4 = 10 ∧
    gqOrder 3 3 = 40 ∧ gqDeg 3 3 = 12 ∧
    gqOrder 4 2 = 45 ∧ gqDeg 4 2 = 12 := by decide
