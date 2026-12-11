-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm12_n3_goldilocks_stationary_unique_maximum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:02:49.41877+00:00
-- url     : https://prove2.me/submissions/90c33bf1-3a1e-4138-bb21-d73da502304f

import Mathlib.Tactic.Ring
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    121 * discQ2 p q - (7 * q - 264 * p) * (7 * q - 264 * p)
      = 50 * (66 * p + 23 * q) * (66 * p + 23 * q) := by
  unfold discQ2; ring
