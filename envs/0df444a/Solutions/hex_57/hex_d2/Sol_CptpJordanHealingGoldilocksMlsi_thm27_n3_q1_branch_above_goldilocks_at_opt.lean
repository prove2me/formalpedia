-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm27_n3_q1_branch_above_goldilocks_at_opt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:05:14.837006+00:00
-- url     : https://prove2.me/submissions/a650d1e0-eae4-4cb0-856b-07fc9619d740

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    fQ1 (-23) 66 12 11 < 0 ∧
    11 * (73 * 66 - 24 * 23) > 12 * 48 * 66 := by
  unfold fQ1
  decide
