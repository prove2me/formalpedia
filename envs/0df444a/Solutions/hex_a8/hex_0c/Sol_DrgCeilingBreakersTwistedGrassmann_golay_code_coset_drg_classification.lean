-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.golay_code_coset_drg_classification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:29:15.513789+00:00
-- url     : https://prove2.me/submissions/074d9ff7-8bfa-45c9-985f-5f836c5032fd

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- Binary Golay coset graphs are triangle-free (a1 = 0) with c2 = 2 -> exact kappa = 1/v > 0
    parabolaMarginNum 4096 24 0 2 = 32760 ∧
    parabolaMarginNum 2048 23 0 2 = 16376 ∧
    parabolaMarginNum 1024 22 0 2 = 8184 ∧
    -- Ternary Golay coset graphs over F_3 have a1 = 1 (from {0, +e_i, -e_i} triangles), c2 = 2 -> M > 0
    -- Extended Ternary Golay [12,6,6] (729v, D=3, k=24, a1=1, c2=2): kappa = 1/4 + 1/729 = 733/2916
    parabolaMarginNum 729 24 1 2 = 5095 ∧
    -- Perfect Ternary Golay [11,6,5] (243v, D=2 Berlekamp-van Lint-Seidel, k=22, a1=1, c2=2): kappa = 247/972
    parabolaMarginNum 243 22 1 2 = 1693 := by
  simp only [bsmDiffNum, bsmExcNum, parabolaMarginNum, twistedGaloisPoly]
  repeat' apply And.intro
  all_goals first | ring | norm_num | decide
