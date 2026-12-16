-- Prove2me | solution 1 for Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:47:27.688837+00:00
-- url     : https://prove2.me/submissions/cf8fe373-c92f-4ce6-833f-b69e538377d9

import Mathlib
import Theorems.hex_8e.hex_98.Thm_Chemotaxis_Paper1_Theorem_1_3_amended_chi_nonpos
import Theorems.hex_dd.hex_45.Thm_Chemotaxis_Paper1_Theorem_1_3_amended_chi_pos_of_lt_half

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hbranch : p.χ ≤ 0 ∨ (0 < p.χ ∧ p.χ < 1 / 2)) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) := by
  rcases hbranch with hnonpos | ⟨hpos, hhalf⟩
  · exact Theorem_1_3_amended_chi_nonpos p hregime hnonpos
  · exact Theorem_1_3_amended_chi_pos_of_lt_half p hregime hpos hhalf
