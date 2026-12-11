-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm27_n3_q1_branch_above_goldilocks_at_opt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:06:33.861277+00:00
-- url     : https://prove2.me/submissions/b0c5ea74-c485-40dd-b155-545fb1034213

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    fQ1 (-23) 66 12 11 < 0 ∧
    11 * (73 * 66 - 24 * 23) > 12 * 48 * 66 := by
  decide
