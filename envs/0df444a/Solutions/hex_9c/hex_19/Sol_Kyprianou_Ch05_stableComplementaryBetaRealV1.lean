-- Prove2me | solution 1 for Kyprianou.Ch05.stableComplementaryBetaRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:01:43.386795+00:00
-- url     : https://prove2.me/submissions/744d49cc-8301-43ac-994c-e4a8758fe152

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Real complementary beta integral. -/
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    (∫ r in (0 : Real)..1, r ^ (-alpha) * (1-r) ^ (alpha-1)) =
      Real.Gamma (1-alpha) * Real.Gamma alpha := by
  have hs : 0 < (((1-alpha : Real) : Complex)).re := by
    simpa using sub_pos.mpr hb
  have ht : 0 < (alpha : Complex).re := by simpa using ha
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have hsum : ((1-alpha : Real) : Complex) + (alpha : Complex) = 1 := by
    push_cast
    ring
  rw [hsum, Complex.Gamma_one, one_mul] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, h, Complex.betaIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro r hr
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hr.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hr.2.le)]
  push_cast
  congr 2 <;> ring
