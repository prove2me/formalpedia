-- Prove2me | solution 1 for WeakCouplingHawkingPage.coexistence_at_quartic_threshold
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:21:01.246171+00:00
-- url     : https://prove2.me/submissions/cb184cc1-abf8-4c09-96eb-788d4e0133e9

import Mathlib
import Definitions.hex_a2.hex_d7.Def_WeakCouplingLandauPolynomial
theorem solution (b : ℝ) (hb : b < 0) :
    WeakCouplingLandauPolynomial (-b / 4) b 0 =
      WeakCouplingLandauPolynomial (-b / 4) b (1 / 2) := by
  unfold WeakCouplingLandauPolynomial
  ring


