-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm25_n3_charpoly_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:06:05.857766+00:00
-- url     : https://prove2.me/submissions/2a9fcf17-2003-40fe-a457-406f2de9da0f

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    (35 * q - 24 * p) + (24 * p + 73 * q) + (53 * q - 24 * p) + (24 * p + 127 * q)
      = 288 * q := by
  omega
