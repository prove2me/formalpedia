-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm16_n3_q2_branch_strict_concavity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:02:51.48858+00:00
-- url     : https://prove2.me/submissions/a2acba35-978a-4f0f-ba96-d08ebb46f55d

import Mathlib.Tactic.Ring
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    11 * discQ2 p q = 6 * (66 * p + 17 * q) * (66 * p + 17 * q) + 675 * q * q := by
  unfold discQ2; ring
