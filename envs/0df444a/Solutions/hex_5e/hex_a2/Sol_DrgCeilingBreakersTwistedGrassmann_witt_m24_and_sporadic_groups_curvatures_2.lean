-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.witt_m24_and_sporadic_groups_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:06:13.952033+00:00
-- url     : https://prove2.me/submissions/c8930ef5-79ac-4aa3-b9d0-268e1f1f95b9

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
  decide
