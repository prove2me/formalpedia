-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.sporadic_c2_eq_1_drg_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:32:06.923174+00:00
-- url     : https://prove2.me/submissions/fc48565a-5109-4c89-9d57-a561aac40e24

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    (bsmDiffNum 28 3 0 1 0 = -60 ∧ 4 - 2 * 3 = -2) ∧
    (bsmDiffNum 32 5 0 1 0 = -196 ∧ 4 - 2 * 5 = -6) ∧
    (bsmDiffNum 36 5 0 1 0 = -220 ∧ 4 - 2 * 5 = -6) ∧
    (bsmDiffNum 57 6 0 1 0 = -460 ∧ 4 - 2 * 6 = -8) ∧
    (bsmDiffNum 90 3 0 1 0 = -184 ∧ 4 - 2 * 3 = -2) ∧
    (bsmDiffNum 102 3 0 1 0 = -208 ∧ 4 - 2 * 3 = -2) := by
  unfold bsmDiffNum; norm_num
