-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.cameron_graph_231_d2_mu3_ceiling_breaker
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:07:04.405928+00:00
-- url     : https://prove2.me/submissions/05945fbf-fb60-4e34-abb6-7efc954bf3f2

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- Cameron graph: srg(231, 30, 9, 3) (M_22 / S(3,6,22) disjoint pairs), D = 2, c_2 = mu = 3
    -- Local spectrum N(w): {9 (x1), 5 (x5), -1 (x19), -3 (x5)}
    -- 1. Negative parabola margin M < 0:
    parabolaMarginNum 231 30 9 3 = -2091 ∧
    -- 2. Strict ceiling breaking at x = 5 (mult 5): 4*3*231*(f(5) - (9/4 + 1/231)) = -1860 < 0
    --    giving f(5) = 19/12 < 9/4 + 1/231 = 2083/924 (deficit -155/231)!
    bsmDiffNum 231 30 9 3 5 = -1860 ∧
    ((4 : Int) * 5 * (5 - 9) + 2 * 30 * (3 - 2) + 3 * (9 + 4) = 19) ∧
    (19 * 77 - 2083 = -620) ∧
    -- 3. Other local eigenvalues x = -1 (x19) and x = -3 (x5) strictly exceed the ceiling:
    bsmDiffNum 231 30 9 3 (-1) = 25860 ∧
    bsmDiffNum 231 30 9 3 (-3) = 49884 ∧
    -- 4. Pseudo-GQ Higman violation: s = 10 > 2^2 = 4 for (231,30,9,3) and s = 21 > 3^2 = 9 for (1408,84,20,4)
    (10 > 2 * 2 ∧ 21 > 3 * 3) := by
  decide
