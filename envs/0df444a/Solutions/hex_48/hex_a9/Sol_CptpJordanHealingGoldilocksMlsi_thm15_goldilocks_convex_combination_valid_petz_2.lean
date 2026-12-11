-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm15_goldilocks_convex_combination_valid_petz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:03:40.978736+00:00
-- url     : https://prove2.me/submissions/69a1bf69-33b3-42c9-a8e6-73bd24e57f01

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    (10 : Int) > 0 ∧ (23 : Int) > 0 ∧ 10 + 23 = 33 ∧ 10 * 0 + 23 * (-1) = -23 ∧ 33 * 2 = 66 := by
  decide
