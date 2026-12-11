-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm02_up_diss_plus_jordan_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:00:18.371326+00:00
-- url     : https://prove2.me/submissions/8e82c156-99bd-4b46-9562-f1c67d95e5fb

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N : Int) :
    (4 * (N - 1) - 2 * (N - 2) = 2 * N) ∧
    (2 * (N - 1) - (N - 2) = N) ∧
    (0 + 2 = 2) := by
  omega
