-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm08_cauchy_bochner_rational_denominator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:04.841046+00:00
-- url     : https://prove2.me/submissions/7850ef0a-ead2-44c0-b611-976d27bdb903

import Mathlib

theorem solution (p q : Int) :
    4 + (q - p) * (q - p) >= 4 := by nlinarith [mul_self_nonneg (q - p)]
