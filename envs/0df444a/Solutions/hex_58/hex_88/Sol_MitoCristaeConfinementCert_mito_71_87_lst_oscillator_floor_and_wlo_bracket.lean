-- Prove2me | solution 1 for MitoCristaeConfinementCert.mito_71_87_lst_oscillator_floor_and_wlo_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:36:23.203841+00:00
-- url     : https://prove2.me/submissions/56ebead7-8c6b-449f-b929-e639dcaaebe9

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution :
    1264 * 1264 = 1597696 /\
    4 * 1597696 = 6390784 /\
    6177 * 6177 = 38155329 /\
    25 * 6390784 > 4 * 38155329 /\
    7569 * 5041 + 6390784 = 44546113 /\
    9400 * 9400 * 5041 < 44546113 * 10000 /\
    44546113 * 10000 < 9401 * 9401 * 5041 := by
  exact ⟨rfl, rfl, rfl, by omega, rfl, by omega, by omega⟩
