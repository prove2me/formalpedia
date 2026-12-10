-- Prove2me | solution 1 for OddDoubledOddSNFCore.t12_o4_snf_ranks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:22:15.433505+00:00
-- url     : https://prove2.me/submissions/fce7819c-9c7e-4172-a984-5d48454d275b

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    20 + 9 + 5 + 1 = binom 7 3 ∧
    20 + 1 + 8 + 5 + 1 = binom 7 3 ∧
    14 + 7 + 13 + 1 = binom 7 3 := by decide
