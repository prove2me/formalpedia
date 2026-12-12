-- Prove2me | solution 1 for MacWilliamsChi2Coding.cert_non_fsd_half_rate_equidivergence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:42:16.90377+00:00
-- url     : https://prove2.me/submissions/5b3831e7-07af-4752-9a7f-3d9ca6507aba

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63_dual = true ∧
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63 = false ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63 = [1, 1, 1, 2, 1, 1, 1] ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63_dual = [1, 0, 4, 0, 3, 0, 0] ∧
    checkMacWilliams 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkPlessMoments 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkChi2Parseval 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true := by
  decide
