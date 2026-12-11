-- Prove2me | solution 1 for ExteriorOperatorJensen.d3_contingency_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:55.201737+00:00
-- url     : https://prove2.me/submissions/0be1c802-6cb4-4239-8eeb-7f5a7f9d80e2

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    (choose 1 0 ^ 3 + choose 1 1 ^ 3 = 2) ∧
    (choose 2 0 ^ 3 + choose 2 1 ^ 3 + choose 2 2 ^ 3 = 10) ∧
    (choose 3 0 ^ 3 + choose 3 1 ^ 3 + choose 3 2 ^ 3 + choose 3 3 ^ 3 = 56) := by
  decide
