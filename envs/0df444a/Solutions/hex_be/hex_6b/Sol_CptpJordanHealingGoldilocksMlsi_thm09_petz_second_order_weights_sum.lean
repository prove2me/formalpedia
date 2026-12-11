-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm09_petz_second_order_weights_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:02:00.259007+00:00
-- url     : https://prove2.me/submissions/f4420030-2ee7-4a49-958a-758c3f181a84

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    2 * (q - 2 * p) + 2 * (q + 2 * p) = 4 * q := by
  omega
