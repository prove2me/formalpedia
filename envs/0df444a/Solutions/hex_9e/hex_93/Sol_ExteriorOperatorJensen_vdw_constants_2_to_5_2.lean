-- Prove2me | solution 2 for ExteriorOperatorJensen.vdw_constants_2_to_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:11:52.58948+00:00
-- url     : https://prove2.me/submissions/d941578e-f653-47f4-9a41-776d59f01986

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    (fact 2 * 2 = 2 ^ 2) ∧
    (fact 3 * 9 = 2 * 3 ^ 3) ∧
    (fact 4 * 32 = 3 * 4 ^ 4) ∧
    (fact 5 * 625 = 24 * 5 ^ 5) := by
  decide
