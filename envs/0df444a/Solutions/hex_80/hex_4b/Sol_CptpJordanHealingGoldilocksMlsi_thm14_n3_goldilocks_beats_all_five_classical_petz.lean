-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm14_n3_goldilocks_beats_all_five_classical_petz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:03:24.363994+00:00
-- url     : https://prove2.me/submissions/64fcd6c8-25a2-4732-a5c4-73139596e932

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    -- SLD (0): Q2 min root < 4/5 < 12/11
    73 * 73 < 25 * 219 ∧
    -- HARM (-1/2): fCub(-1/2, 9/10) < 0 < fCub(-1/2, 19/20) => min root < 19/20 < 12/11
    fCub (-1) 2 9 10 < 0 ∧ fCub (-1) 2 19 20 > 0 ∧
    -- WY (-1/8): Q2 min root < 1 < 12/11
    512 < 825 ∧
    -- BKM (-1/6): exact root 1 < 12/11
    fQ2 (-1) 6 1 1 = 0 ∧
    -- KMS (-1/4): Q2 min root < 12/11
    2 * 73 * 73 < 121 * 123 := by
  decide
