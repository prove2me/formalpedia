-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm10_bochner_n2_exact_sylvester_minors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:04.892842+00:00
-- url     : https://prove2.me/submissions/c69313ae-df4c-4ab5-82f1-f5676512e1f4

import Mathlib

theorem solution :
    ((1 : Int) > 0) /\ ((75 : Int) - 64 = 11) /\ ((25 : Int) - 32 + 32 - 24 = 1) := by
  norm_num
