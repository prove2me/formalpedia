-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_tetracode_4_2_3_mds_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:42:33.571349+00:00
-- url     : https://prove2.me/submissions/81355733-8e74-49c0-a3b3-512b5312b03d

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkDualOrthogonal 3 G_tetracode42 G_tetracode42 = true ∧
    weightEnumFromGen 3 4 G_tetracode42 = [1, 0, 0, 8, 0] ∧
    checkMacWilliams 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkPlessMoments 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkChi2Parseval 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true := by
  decide
