-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.cameron_graph_231_d2_mu3_ceiling_breaker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:32:33.841612+00:00
-- url     : https://prove2.me/submissions/e8b5a3dc-28f1-487b-9a2a-e6e7ad432bf6

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    parabolaMarginNum 231 30 9 3 = -2091 ∧
    bsmDiffNum 231 30 9 3 5 = -1860 ∧
    ((4 : Int) * 5 * (5 - 9) + 2 * 30 * (3 - 2) + 3 * (9 + 4) = 19) ∧
    (19 * 77 - 2083 = -620) ∧
    bsmDiffNum 231 30 9 3 (-1) = 25860 ∧
    bsmDiffNum 231 30 9 3 (-3) = 49884 ∧
    (10 > 2 * 2 ∧ 21 > 3 * 3) := by
  unfold parabolaMarginNum bsmDiffNum; norm_num
