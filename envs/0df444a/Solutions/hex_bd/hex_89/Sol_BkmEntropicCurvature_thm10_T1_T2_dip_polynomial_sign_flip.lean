-- Prove2me | solution 1 for BkmEntropicCurvature.thm10_T1_T2_dip_polynomial_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:17:08.30861+00:00
-- url     : https://prove2.me/submissions/e1a8ddca-5cdc-492c-ab48-c6c6e401f5c4

import Mathlib.Tactic
theorem solution :
    (45 - 48 * 1 - 5 * 1 * 1 = (-8 : Int)) /\
    ((-8 : Int) * 135 = (-1 : Int) * 1080) /\
    (45 * 81 - 48 * 4 * 9 - 5 * 16 = (1837 : Int)) /\
    ((48 : Int) * 48 + 4 * 5 * 45 = 36 * 89) := by norm_num
