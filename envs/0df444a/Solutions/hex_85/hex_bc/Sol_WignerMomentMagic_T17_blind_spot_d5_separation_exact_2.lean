-- Prove2me | solution 2 for WignerMomentMagic.T17_blind_spot_d5_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:45:21.842078+00:00
-- url     : https://prove2.me/submissions/bfc63f67-4325-4550-89a5-e59aaabcd62e

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution :
    sumRaw bs_d5 = 40 ∧
    sumNeg bs_d5 = 4 ∧
    sumPow 1 bs_d5 * sumPow 3 bs_d5 > sumPow 2 bs_d5 * sumPow 2 bs_d5 ∧
    sumPow 2 bs_d5 * sumPow 2 bs_d5 * sumPow 2 bs_d5 <
      sumPow 1 bs_d5 * sumPow 1 bs_d5 * sumPow 4 bs_d5 ∧
    sumXPolySq [-16, 10, -1] bs_d5 < 0 := by
  decide
