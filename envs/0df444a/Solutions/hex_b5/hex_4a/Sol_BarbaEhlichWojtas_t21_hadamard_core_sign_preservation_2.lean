-- Prove2me | solution 2 for BarbaEhlichWojtas.t21_hadamard_core_sign_preservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:53:00.373677+00:00
-- url     : https://prove2.me/submissions/697c36af-883e-422d-ba51-f063e3bffcb9

import Mathlib

theorem solution (r : Int) (hr : r ≥ 1) :
    2 * r - 1 > 0 ∧ 2 * r * r + r - 1 > 0 := by
  constructor <;> nlinarith
