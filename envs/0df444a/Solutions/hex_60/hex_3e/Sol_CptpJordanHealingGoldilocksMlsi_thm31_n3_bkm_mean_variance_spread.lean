-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:03:51.315284+00:00
-- url     : https://prove2.me/submissions/2f97adf5-0c1b-40d7-a097-cd5df4934e37

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    (8 + 10 + 10 + 11 + 13 + 13 + 13 + 18 : Int) = 96 ∧
    (8*8 + 10*10 + 10*10 + 11*11 + 13*13 + 13*13 + 13*13 + 18*18 : Int) = 1216 ∧
    1216 = 19 * 64 ∧
    1216 * 8 - 96 * 96 = 512 := by decide
