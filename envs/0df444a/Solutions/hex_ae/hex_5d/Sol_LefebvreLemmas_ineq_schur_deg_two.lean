-- Prove2me | solution 1 for LefebvreLemmas.ineq_schur_deg_two
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:48:41.335711+00:00
-- url     : https://prove2.me/submissions/1bc135b8-fedc-4e19-8a33-ca0dff0a660e

import Mathlib

set_option autoImplicit false

theorem solution (a b c : ℝ) :
    0 ≤ a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b) := by
  have e : a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b) =
      ((a - b) * (a + b - c)) ^ 2 / 2 + ((b - c) * (b + c - a)) ^ 2 / 2 +
        ((c - a) * (c + a - b)) ^ 2 / 2 := by ring
  rw [e]
  positivity
