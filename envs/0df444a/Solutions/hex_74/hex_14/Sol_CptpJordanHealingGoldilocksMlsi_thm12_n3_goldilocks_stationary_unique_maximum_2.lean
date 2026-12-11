-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm12_n3_goldilocks_stationary_unique_maximum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:02:50.919118+00:00
-- url     : https://prove2.me/submissions/bea39f2d-8a15-473b-822f-cecf73a1f25a

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    121 * discQ2 p q - (7 * q - 264 * p) * (7 * q - 264 * p)
      = 50 * (66 * p + 23 * q) * (66 * p + 23 * q) := by
  unfold discQ2
  grind
