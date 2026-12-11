-- Prove2me | solution 1 for WignerMomentMagic.T16_blind_spot_d3_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:35.388131+00:00
-- url     : https://prove2.me/submissions/9b4c1b7c-f988-4b85-b7f7-71dadb368ca0

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution :
    sumRaw bs_d3 = 24 ∧
    sumNeg bs_d3 = 2 ∧
    sumPow 1 bs_d3 * sumPow 3 bs_d3 > sumPow 2 bs_d3 * sumPow 2 bs_d3 ∧
    sumPow 2 bs_d3 * sumPow 2 bs_d3 * sumPow 2 bs_d3 <
      sumPow 1 bs_d3 * sumPow 1 bs_d3 * sumPow 4 bs_d3 ∧
    sumXPolySq [-16, 10, -1] bs_d3 < 0 := by decide
