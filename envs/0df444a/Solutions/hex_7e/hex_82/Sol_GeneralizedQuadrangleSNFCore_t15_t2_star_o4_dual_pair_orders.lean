-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t15_t2_star_o4_dual_pair_orders
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:49:22.660875+00:00
-- url     : https://prove2.me/submissions/107d7612-c64b-4fa5-8ffb-8e87caaef363

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    gqOrder 3 5 = 64 ∧ gqOrder 5 3 = 96 ∧
    gqOrder 2 4 = 27 ∧ gqOrder 4 2 = 45 := by decide
