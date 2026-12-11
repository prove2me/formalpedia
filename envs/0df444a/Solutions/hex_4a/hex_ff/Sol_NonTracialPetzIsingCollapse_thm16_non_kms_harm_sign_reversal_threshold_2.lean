-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm16_non_kms_harm_sign_reversal_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:00:06.736324+00:00
-- url     : https://prove2.me/submissions/e2fa268e-6897-4f07-82a2-41a840570be7

import Mathlib.Tactic
theorem solution (a d : Int) (hd : d > 0) (ha : a ≥ 8 * d) :
    a * a + d * d > 64 * d * d := by nlinarith
