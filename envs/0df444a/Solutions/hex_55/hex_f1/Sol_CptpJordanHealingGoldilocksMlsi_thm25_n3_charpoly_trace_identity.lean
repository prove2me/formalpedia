-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm25_n3_charpoly_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:05:44.495485+00:00
-- url     : https://prove2.me/submissions/9a75f948-f770-43c0-ba5d-64c97d51ecda

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    (35 * q - 24 * p) + (24 * p + 73 * q) + (53 * q - 24 * p) + (24 * p + 127 * q)
      = 288 * q := by
  omega
