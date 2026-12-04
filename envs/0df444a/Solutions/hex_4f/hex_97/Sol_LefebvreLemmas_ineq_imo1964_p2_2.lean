-- Prove2me | solution 2 for LefebvreLemmas.ineq_imo1964_p2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:25.181234+00:00
-- url     : https://prove2.me/submissions/cbfa4794-0615-4bcf-b714-47e5b513edc2

import Mathlib

set_option autoImplicit false

theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 2 * (b + c - a) + b ^ 2 * (c + a - b) + c ^ 2 * (a + b - c) ≤ 3 * a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg ha.le (sq_nonneg (b - c)),
      mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
