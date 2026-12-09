-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t12_w3_vs_q43_rank2_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:48:32.234231+00:00
-- url     : https://prove2.me/submissions/98e6d639-af85-407a-92ea-4df5e144fc80

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    16 + 8 + 15 + 1 = 40 ∧
    10 + 14 + 6 + 9 + 1 = 40 ∧
    16 - 10 = 6 := by decide
