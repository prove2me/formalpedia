-- Prove2me | solution 2 for WignerMomentMagic.T16_blind_spot_d3_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:45:10.379181+00:00
-- url     : https://prove2.me/submissions/302d7dd1-c319-49f4-ac53-39e25275fdd1

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution :
    sumRaw bs_d3 = 24 ∧
    sumNeg bs_d3 = 2 ∧
    sumPow 1 bs_d3 * sumPow 3 bs_d3 > sumPow 2 bs_d3 * sumPow 2 bs_d3 ∧
    sumPow 2 bs_d3 * sumPow 2 bs_d3 * sumPow 2 bs_d3 <
      sumPow 1 bs_d3 * sumPow 1 bs_d3 * sumPow 4 bs_d3 ∧
    sumXPolySq [-16, 10, -1] bs_d3 < 0 := by
  decide
