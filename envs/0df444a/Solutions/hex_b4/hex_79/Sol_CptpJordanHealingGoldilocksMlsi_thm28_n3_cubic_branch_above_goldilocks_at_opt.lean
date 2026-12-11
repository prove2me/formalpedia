-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm28_n3_cubic_branch_above_goldilocks_at_opt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:05:00.075694+00:00
-- url     : https://prove2.me/submissions/bbdc3d76-9895-4ae2-844b-ed471555db17

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    fCub (-23) 66 12 11 < 0 ∧
    (3 * 576 * 12 * 12 * 66 * 66
      + 2 * (-576 * (-23) - 3048 * 66) * 12 * 11 * 66
      + (-1368 * (-23) * (-23) + 1128 * (-23) * 66 + 5122 * 66 * 66) * 11 * 11) > 0 ∧
    (6 * 576 * 12 * 66 + 2 * (-576 * (-23) - 3048 * 66) * 11) < 0 := by
  unfold fCub
  decide
