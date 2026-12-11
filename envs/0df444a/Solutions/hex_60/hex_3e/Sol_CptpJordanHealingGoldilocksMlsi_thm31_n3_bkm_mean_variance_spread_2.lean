-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:07:24.952305+00:00
-- url     : https://prove2.me/submissions/ba52f39b-4d12-4d58-9537-c2be7d55fc42

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    (8 + 10 + 10 + 11 + 13 + 13 + 13 + 18 : Int) = 96 ∧
    (8*8 + 10*10 + 10*10 + 11*11 + 13*13 + 13*13 + 13*13 + 18*18 : Int) = 1216 ∧
    1216 = 19 * 64 ∧
    1216 * 8 - 96 * 96 = 512 := by
  decide
