-- Prove2me | solution 1 for LefebvreLemmas.geo_padoa_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:00:12.150755+00:00
-- url     : https://prove2.me/submissions/c6c7eb7f-2880-4d75-ac8c-9db22bb5a0ac

import Mathlib

set_option autoImplicit false

universe u
theorem solution {P : Type u} [MetricSpace P] (a b c : P) :
    (dist a b + dist b c - dist c a) * (dist b c + dist c a - dist a b) *
        (dist c a + dist a b - dist b c) ≤ dist a b * dist b c * dist c a := by
  let p := dist a b
  let q := dist b c
  let r := dist c a
  change (p + q - r) * (q + r - p) * (r + p - q) ≤ p * q * r
  have hx : 0 ≤ p + q - r := by dsimp [p,q,r]; linarith [dist_triangle a b c, dist_comm a c]
  have hy : 0 ≤ q + r - p := by dsimp [p,q,r]; linarith [dist_triangle b c a, dist_comm a b]
  have hz : 0 ≤ r + p - q := by dsimp [p,q,r]; linarith [dist_triangle c a b, dist_comm b c]
  nlinarith only [mul_nonneg hx (sq_nonneg (p - q)), mul_nonneg hy (sq_nonneg (q - r)), mul_nonneg hz (sq_nonneg (r - p))]
