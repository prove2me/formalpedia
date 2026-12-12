-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.sporadic_c2_eq_1_drg_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:06:31.093565+00:00
-- url     : https://prove2.me/submissions/67616113-d596-4e56-b4ff-bbe2745e8101

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- Every c_2 = 1, a_1 = 0 DRG has exact kappa = 1 - k/2 = (4 - 2*k)/4
    -- Coxeter (28v, D=4, k=3): -1/2
    (bsmDiffNum 28 3 0 1 0 = -60 ∧ 4 - 2 * 3 = -2) ∧
    -- Wells (32v, D=4, k=5): -3/2
    (bsmDiffNum 32 5 0 1 0 = -196 ∧ 4 - 2 * 5 = -6) ∧
    -- Sylvester (36v, D=3, k=5): -3/2
    (bsmDiffNum 36 5 0 1 0 = -220 ∧ 4 - 2 * 5 = -6) ∧
    -- Perkel (57v, D=3, k=6): -2
    (bsmDiffNum 57 6 0 1 0 = -460 ∧ 4 - 2 * 6 = -8) ∧
    -- Foster (90v, D=8, k=3): -1/2
    (bsmDiffNum 90 3 0 1 0 = -184 ∧ 4 - 2 * 3 = -2) ∧
    -- Biggs-Smith (102v, D=7, k=3): -1/2
    (bsmDiffNum 102 3 0 1 0 = -208 ∧ 4 - 2 * 3 = -2) := by
  decide
