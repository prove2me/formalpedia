-- Prove2me | solution 1 for BarbaEhlichWojtas.t33_ew_universal_l4_secant_bifurcation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:52:08.729667+00:00
-- url     : https://prove2.me/submissions/b62cfb85-74f5-445b-9274-506521ce5953

import Mathlib

theorem solution (m : Int) :
    (23 * m * m - 28 * m + 8) * (23 * m * m - 28 * m + 8)
      - 64 * (2 * m - 1) * (2 * m - 1) * (2 * m - 1) * (m - 1)
    = m * m * m * (17 * m - 8) := by
  ring
