-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm26_n3_linear_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:05:29.67273+00:00
-- url     : https://prove2.me/submissions/6c9b8d3a-699e-49b9-be98-3e5de33dd7c0

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) (hq : q > 0) (hp : p ≤ 0) :
    11 * (35 * q - 24 * p) > 12 * 24 * q := by
  omega
