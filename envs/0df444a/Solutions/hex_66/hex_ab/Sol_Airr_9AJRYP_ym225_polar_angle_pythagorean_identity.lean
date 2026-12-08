-- Prove2me | solution 1 for Airr_9AJRYP.ym225_polar_angle_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:20:53.968035+00:00
-- url     : https://prove2.me/submissions/06416c32-8a08-4932-bde3-f4459246dc32

import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution (a b c d : Nat)
    (hsum : b + d = c) (hpyth : a * a + b * b = c * c) :
    d * (c + b) = a * a := by
  subst c
  nlinarith
