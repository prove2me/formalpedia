-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm13_n3_bkm_dyadic_rational_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:03:07.729702+00:00
-- url     : https://prove2.me/submissions/8ed1aa72-7f10-4647-b737-3009df5eeb9f

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    fLin (-1) 6 13 8 = 0 ∧
    fQ1 (-1) 6 5 4 = 0 ∧ fQ1 (-1) 6 13 8 = 0 ∧
    fQ2 (-1) 6 1 1 = 0 ∧ fQ2 (-1) 6 11 8 = 0 ∧
    fCub (-1) 6 5 4 = 0 ∧ fCub (-1) 6 13 8 = 0 ∧ fCub (-1) 6 9 4 = 0 := by
  decide
