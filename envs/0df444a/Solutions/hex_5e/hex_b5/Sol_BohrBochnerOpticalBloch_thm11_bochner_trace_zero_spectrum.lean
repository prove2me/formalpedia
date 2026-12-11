-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm11_bochner_trace_zero_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:04.047337+00:00
-- url     : https://prove2.me/submissions/e88d14d1-48e0-43d1-8b73-c1c7dbfd85be

import Mathlib

theorem solution (r : Int) :
    r * (-1) + r = 0 := by ring
