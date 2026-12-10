-- Prove2me | solution 1 for MindUpload.TransientAliasing.exactOneStepAmbiguityFromIdempotentTwoStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:07:20.468601+00:00
-- url     : https://prove2.me/submissions/728ba11c-3ba8-43b5-b2d5-ffa3a492d717

import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing

theorem solution
    {R : Type*} [Ring R] (P T X : R) (hP : P * P = P) :
    (X * X = P ∧ (X * X) * X = T) ↔
      (T * T = P ∧ T * P = T ∧ P * T = T ∧
        ∃ D : R, X = T + D ∧ P * D = 0 ∧ D * P = 0 ∧ D * D = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hPX : P * X = T := by rw [← h1]; exact h2
    have hXP : X * P = T := by rw [← h1, ← h2, mul_assoc]
    have hTX : T * X = P := by rw [← hPX, mul_assoc, h1, hP]
    have hXT : X * T = P := by rw [← hXP, ← mul_assoc, h1, hP]
    have hPT : P * T = T := by rw [← hPX, ← mul_assoc, hP]
    have hTP : T * P = T := by rw [← hXP, mul_assoc, hP]
    have hTT : T * T = P := by
      calc T * T = T * (P * X) := by rw [hPX]
        _ = (T * P) * X := by rw [mul_assoc]
        _ = T * X := by rw [hTP]
        _ = P := hTX
    refine ⟨hTT, hTP, hPT, X - T, by abel, ?_, ?_, ?_⟩
    · rw [mul_sub, hPX, hPT, sub_self]
    · rw [sub_mul, hXP, hTP, sub_self]
    · rw [mul_sub, sub_mul, sub_mul, h1, hXT, hTX, hTT]; abel
  · rintro ⟨hTT, hTP, hPT, D, hX, hPD, hDP, hDD⟩
    have hTD : T * D = 0 := by calc T * D = (T * P) * D := by rw [hTP]
        _ = T * (P * D) := by rw [mul_assoc]
        _ = 0 := by rw [hPD, mul_zero]
    have hDT : D * T = 0 := by calc D * T = D * (P * T) := by rw [hPT]
        _ = (D * P) * T := by rw [mul_assoc]
        _ = 0 := by rw [hDP, zero_mul]
    have hXX : X * X = P := by
      rw [hX]
      calc (T + D) * (T + D) = T * T + T * D + D * T + D * D := by noncomm_ring
        _ = P := by rw [hTT, hTD, hDT, hDD]; simp
    refine ⟨hXX, ?_⟩
    rw [hXX, hX, mul_add, hPT, hPD, add_zero]

