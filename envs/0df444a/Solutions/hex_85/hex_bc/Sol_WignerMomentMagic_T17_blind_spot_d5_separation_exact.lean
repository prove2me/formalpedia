-- Prove2me | solution 1 for WignerMomentMagic.T17_blind_spot_d5_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:34.040718+00:00
-- url     : https://prove2.me/submissions/8f87b679-e124-453a-a09f-356084871f00

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution :
    sumRaw bs_d5 = 40 ∧
    sumNeg bs_d5 = 4 ∧
    sumPow 1 bs_d5 * sumPow 3 bs_d5 > sumPow 2 bs_d5 * sumPow 2 bs_d5 ∧
    sumPow 2 bs_d5 * sumPow 2 bs_d5 * sumPow 2 bs_d5 <
      sumPow 1 bs_d5 * sumPow 1 bs_d5 * sumPow 4 bs_d5 ∧
    sumXPolySq [-16, 10, -1] bs_d5 < 0 := by decide
