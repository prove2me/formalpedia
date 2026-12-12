-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm40_lambda_split_params
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:45:54.071551+00:00
-- url     : https://prove2.me/submissions/7e7727a1-6411-4fed-9f02-241045afdd3c

import Mathlib
theorem solution :
    (21 : Int) + 29 = 50 ∧ 0 < (21 : Int) ∧ 0 < (29 : Int) := by norm_num
