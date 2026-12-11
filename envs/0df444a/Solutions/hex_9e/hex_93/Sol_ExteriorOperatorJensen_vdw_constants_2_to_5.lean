-- Prove2me | solution 1 for ExteriorOperatorJensen.vdw_constants_2_to_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:51.937044+00:00
-- url     : https://prove2.me/submissions/8dfbc0d5-4a65-4a54-b37a-8bd9f3b73699

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    (fact 2 * 2 = 2 ^ 2) ∧
    (fact 3 * 9 = 2 * 3 ^ 3) ∧
    (fact 4 * 32 = 3 * 4 ^ 4) ∧
    (fact 5 * 625 = 24 * 5 ^ 5) := by
  decide
