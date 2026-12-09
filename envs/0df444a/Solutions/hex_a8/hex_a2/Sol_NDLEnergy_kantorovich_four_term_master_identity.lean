-- Prove2me | solution 1 for NDLEnergy.kantorovich_four_term_master_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:49.945157+00:00
-- url     : https://prove2.me/submissions/dc1809ea-334a-4db2-a473-d09f46f13f43

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (D M S R P Gap Dir E2 : Int)
    (hE2 : E2 = (D + 1) * P - D * (S * S - R) - Gap)
    (hDir : Dir = 2 * (M * S - P)) :
    4 * D * E2 =
      (D + 1) * (D + 1) * (M * M) + 4 * (D * D) * R
      - (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M)
      - 4 * D * Gap - 2 * D * (D + 1) * Dir := by
  subst hE2 hDir; grind
