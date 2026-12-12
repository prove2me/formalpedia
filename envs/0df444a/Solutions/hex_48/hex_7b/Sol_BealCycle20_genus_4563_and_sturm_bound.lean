-- Prove2me | solution 1 for BealCycle20.genus_4563_and_sturm_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:09:50.974985+00:00
-- url     : https://prove2.me/submissions/73c4e69c-f454-42f1-b0a0-b9b0d2c33831

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution :
    4563 = 3 ^ 3 * 13 ^ 2 ∧
    6552 * 3 * 13 = 4563 * 4 * 14 ∧
    (1 + 2 + 2 + 1) * (1 + 12 + 1) = 84 ∧
    1 + 6552 / 12 - 84 / 2 = 505 ∧
    6552 % 12 = 0 ∧
    6552 / 6 = 1092 ∧
    6552 % 6 = 0 ∧
    2 + 2 + 1 + 7 + 2 = 14 ∧
    4 + 4 + 2 + 1 + 2 = 13 := by
  decide
