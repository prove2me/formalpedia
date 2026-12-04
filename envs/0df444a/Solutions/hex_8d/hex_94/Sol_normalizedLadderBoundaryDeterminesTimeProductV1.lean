-- Prove2me | solution 1 for normalizedLadderBoundaryDeterminesTimeProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:40.354552+00:00
-- url     : https://prove2.me/submissions/7a8a3a6a-c627-4d6c-87fd-9a554810df35

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (psi kPlusBoundary kMinusBoundary : ℝ → ℂ) (kPlusTime kMinusTime : ℝ → ℂ)
    (c₁ c₂ : ℝ)
    (hNonzero : ∃ theta : ℝ, psi theta ≠ 0)
    (hNorm : ∀ theta : ℝ, kPlusBoundary theta * kMinusBoundary theta = psi theta)
    (hBoundary : ∀ theta : ℝ, (↑(c₁*c₂) : ℂ) * psi theta =
      kPlusBoundary theta * kMinusBoundary theta)
    (hTime : ∀ r : ℝ, 0 < r → kPlusTime r * kMinusTime r = (↑(c₁*c₂*r) : ℂ)) :
    c₁*c₂ = 1 ∧ ∀ r : ℝ, 0 < r → kPlusTime r * kMinusTime r = (↑r : ℂ) := by
  obtain ⟨theta,htheta⟩ := hNonzero
  have hc : (↑(c₁*c₂) : ℂ) = 1 := by
    apply mul_right_cancel₀ htheta
    calc
      (↑(c₁*c₂) : ℂ) * psi theta = kPlusBoundary theta * kMinusBoundary theta := hBoundary theta
      _ = 1 * psi theta := by rw [one_mul,hNorm]
  have hr : c₁*c₂ = 1 := by exact_mod_cast hc
  refine ⟨hr,?_⟩
  intro r hp
  rw [hTime r hp, hr, one_mul]
