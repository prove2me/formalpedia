-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.c2_eq_2_ceiling_breaking_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:27:09.96487+00:00
-- url     : https://prove2.me/submissions/e22c3897-b2e7-41d1-a4f2-8c0413072a33

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (v k a1 x : Int) :
    bsmDiffNum v k a1 2 x = 4 * (v * (2 - x * (a1 - x)) - 2) := by
  unfold bsmDiffNum
  grind
