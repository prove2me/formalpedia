-- Prove2me | solution 1 for OddDoubledOddSNFCore.t13_o5_snf_ranks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:22:27.22533+00:00
-- url     : https://prove2.me/submissions/709c150f-6953-41ba-a5a8-59a732b09fb1

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    70 + 29 + 19 + 7 + 1 = binom 9 4 ∧
    78 + 5 + 16 + 19 + 7 + 1 = binom 9 4 ∧
    83 + 7 + 9 + 18 + 1 + 8 = binom 9 4 := by decide
