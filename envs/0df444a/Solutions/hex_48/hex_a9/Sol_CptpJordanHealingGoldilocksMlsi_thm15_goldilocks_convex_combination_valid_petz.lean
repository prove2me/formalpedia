-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm15_goldilocks_convex_combination_valid_petz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:02:50.513869+00:00
-- url     : https://prove2.me/submissions/d7fc078e-5ee1-40d8-9275-cc483a49bce8

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    (10 : Int) > 0 ∧ (23 : Int) > 0 ∧ 10 + 23 = 33 ∧ 10 * 0 + 23 * (-1) = -23 ∧ 33 * 2 = 66 := by
  decide
