-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm26_n3_linear_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:06:22.317321+00:00
-- url     : https://prove2.me/submissions/53ac0655-bb9c-4429-81a1-a3fe636ab74a

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) (hq : q > 0) (hp : p ≤ 0) :
    11 * (35 * q - 24 * p) > 12 * 24 * q := by
  omega
