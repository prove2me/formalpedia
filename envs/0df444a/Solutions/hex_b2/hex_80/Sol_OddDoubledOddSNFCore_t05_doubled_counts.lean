-- Prove2me | solution 1 for OddDoubledOddSNFCore.t05_doubled_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:20:28.044705+00:00
-- url     : https://prove2.me/submissions/9492f469-3614-4ecd-92f9-abd1633b380f

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    doubledVertexCount 3 = 20 ∧
    doubledVertexCount 4 = 70 ∧
    doubledVertexCount 5 = 252 ∧
    doubledVertexCount 6 = 924 := by decide
