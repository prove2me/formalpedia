-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountedMeshSecondMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:03:12.176776+00:00
-- url     : https://prove2.me/submissions/c3c46cc7-b9bf-492c-814e-2010706515d0

import Mathlib.Tactic
set_option autoImplicit false

theorem solution
    (A B C K J a b : Real)
    (hK : K ≤ 1) (hJ : J ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ 2 * K) (hB : B ≤ 2 * J)
    (hC : K + J - b * K - a * J ≤ C) :
    A + B - 2 * C ≤ 2 * (a + b) := by
  have h1 : b * K ≤ b := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hK)]
  have h2 : a * J ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hJ)]
  linarith
