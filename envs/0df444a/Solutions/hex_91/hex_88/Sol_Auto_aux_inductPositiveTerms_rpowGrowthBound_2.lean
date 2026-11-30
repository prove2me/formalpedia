-- Prove2me | solution 2 for Auto.aux_inductPositiveTerms.rpowGrowthBound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:48:06.437609+00:00
-- url     : https://prove2.me/submissions/1a711efa-e31a-4f52-8941-de1d15bfffae

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(A D h q a : ℝ)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    (A * (D + h + q)) ^ a ≤
      A ^ (2 : ℕ) * D ^ a * (1 + h) ^ (2 : ℕ) * (1 + q) ^ (2 : ℕ) := by
  have hX : 0 ≤ A * (D + h + q) := by positivity
  have hle : A * (D + h + q) ≤ A * D * ((1 + h) * (1 + q)) := by
    have : D + h + q ≤ D * ((1 + h) * (1 + q)) := by nlinarith [mul_nonneg hh hq]
    nlinarith
  have h1 : (A * (D + h + q)) ^ a ≤ (A * D * ((1 + h) * (1 + q))) ^ a :=
    Real.rpow_le_rpow hX hle ha0
  have hR : (A * D * ((1 + h) * (1 + q))) ^ a = A ^ a * D ^ a * ((1 + h) * (1 + q)) ^ a := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [hR] at h1
  have hA2 : A ^ a ≤ A ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num; linarith)
  have hP2 : ((1 + h) * (1 + q)) ^ a ≤ ((1 + h) * (1 + q)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num; linarith)
  have hDa : 0 ≤ D ^ a := Real.rpow_nonneg (by linarith) _
  calc (A * (D + h + q)) ^ a ≤ A ^ a * D ^ a * ((1 + h) * (1 + q)) ^ a := h1
    _ ≤ A ^ (2 : ℕ) * D ^ a * ((1 + h) * (1 + q)) ^ (2 : ℕ) := by
        gcongr
    _ = A ^ (2 : ℕ) * D ^ a * (1 + h) ^ (2 : ℕ) * (1 + q) ^ (2 : ℕ) := by ring
