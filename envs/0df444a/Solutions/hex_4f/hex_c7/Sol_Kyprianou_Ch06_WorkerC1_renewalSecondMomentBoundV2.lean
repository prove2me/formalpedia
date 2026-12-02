-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalSecondMomentBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:14:32.315306+00:00
-- url     : https://prove2.me/submissions/a5d42633-8b18-4a7e-92fe-3e2a585e20b0

import Mathlib
set_option autoImplicit false
theorem solution
    (q r : Real) (hr0 : 0 ≤ r) (hrq : r ≤ q) (hq1 : q < 1) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by
  have hq0 : 0 ≤ q := le_trans hr0 hrq
  have h1q : 0 ≤ 1 - q := by
    linarith
  have h1r : 0 < 1 - r := by
    linarith
  have h1q2 : 1 + q ≤ 2 := by
    linarith
  have hmul : (1 - q) * (1 + q) ≤ (1 - q) * 2 := by
    apply mul_le_mul_of_nonneg_left h1q2 h1q
  have hle : (1 - q) * 2 ≤ 2 * (1 - r) := by
    nlinarith
  have h : (1 - q) * (1 + q) ≤ 2 * (1 - r) := le_trans hmul hle
  rw [div_le_iff₀ h1r]
  linarith
