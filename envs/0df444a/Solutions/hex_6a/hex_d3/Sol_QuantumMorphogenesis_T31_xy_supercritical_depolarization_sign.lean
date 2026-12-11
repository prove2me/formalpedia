-- Prove2me | solution 1 for QuantumMorphogenesis.T31_xy_supercritical_depolarization_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:19:33.811436+00:00
-- url     : https://prove2.me/submissions/25e7bfbc-8a8c-4964-a710-a766c761fc0d

import Mathlib

theorem solution (cx cy z0 ab_prod : Int)
    (hreac : 0 < (cy - cx) * z0) (hab : 0 < ab_prod) :
    z0 * ((cx - cy) * ab_prod) < 0 := by
  have := mul_pos hreac hab
  nlinarith
