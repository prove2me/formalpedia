-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.witt_m24_and_sporadic_groups_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:28:57.403744+00:00
-- url     : https://prove2.me/submissions/21f1cbe4-f43a-449d-8aa9-0fc118574c71

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- Witt M_24 near hexagon (759v, D=3, k=30, a1=1, c2=3): M > 0 => kappa = 1/4 + 1/759 = 763/3036
    parabolaMarginNum 759 30 1 3 = 53877 ∧
    -- Witt M_22 (330v, D=4, k=7, a1=0, c2=1): 4*(1 - (2*7 - 0)/4) = -10 => kappa = -5/2
    bsmDiffNum 330 7 0 1 0 = -3304 ∧
    (4 - (2 * 7 - 0)) = -10 ∧
    -- Livingstone J_1 (266v, D=4, k=11, a1=0, c2=1): 4*(1 - (2*11 - 0)/4) = -18 => kappa = -9/2
    bsmDiffNum 266 11 0 1 0 = -4792 ∧
    (4 - (2 * 11 - 0)) = -18 := by
  simp only [bsmDiffNum, bsmExcNum, parabolaMarginNum, twistedGaloisPoly]
  repeat' apply And.intro
  all_goals first | ring | norm_num | decide
