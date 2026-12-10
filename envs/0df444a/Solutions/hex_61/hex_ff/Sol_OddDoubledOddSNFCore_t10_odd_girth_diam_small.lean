-- Prove2me | solution 1 for OddDoubledOddSNFCore.t10_odd_girth_diam_small
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:21:46.710703+00:00
-- url     : https://prove2.me/submissions/f82f8981-340c-40eb-b1cf-d1cfbcaf0fd4

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    (oddDegree 3 = 3 ∧ 2 * 3 - 1 = 5) ∧
    (oddDegree 4 = 4 ∧ 2 * 4 - 1 = 7) ∧
    (oddDegree 5 = 5 ∧ 2 * 5 - 1 = 9) := by decide
