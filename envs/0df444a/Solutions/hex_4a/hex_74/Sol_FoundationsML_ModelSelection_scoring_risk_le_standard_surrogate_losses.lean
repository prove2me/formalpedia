-- Prove2me | solution 1 for FoundationsML.ModelSelection.scoring_risk_le_standard_surrogate_losses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:22.974162+00:00
-- url     : https://prove2.me/submissions/003201bd-63f3-4402-81bb-888d648997fa

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_65.hex_42.Thm_FoundationsML_ModelSelection_scoring_risk_le_expected_phi_loss
import Theorems.hex_27.hex_b1.Thm_FoundationsML_ModelSelection_standard_convex_surrogates_bound_zero_one_loss

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    (Integrable (fun x => PhiLossPointwise η (fun u => max 0 (1 + u)) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => max 0 (1 + u)) h) ∧
    (Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η Real.exp h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => Real.logb 2 (1 + Real.exp u)) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => Real.logb 2 (1 + Real.exp u)) h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => (1 + u) ^ 2) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => (1 + u) ^ 2) h) ∧
    (Integrable (fun x => PhiLossPointwise η (fun u => (max 0 (1 + u)) ^ 2) x (h x)) DX →
      ScoringRisk DX η h ≤ ExpectedPhiLoss DX η (fun u => (max 0 (1 + u)) ^ 2) h) := by
  obtain ⟨⟨-, -, b1⟩, ⟨-, -, b2⟩, ⟨-, -, b3⟩, ⟨-, b4⟩, ⟨-, -, b5⟩⟩ :=
    standard_convex_surrogates_bound_zero_one_loss
  exact ⟨fun hi => scoring_risk_le_expected_phi_loss DX η hη_meas hη _ b1 h hh_meas hi,
    fun hi => scoring_risk_le_expected_phi_loss DX η hη_meas hη _ b2 h hh_meas hi,
    fun hi => scoring_risk_le_expected_phi_loss DX η hη_meas hη _ b3 h hh_meas hi,
    fun hi => scoring_risk_le_expected_phi_loss DX η hη_meas hη _ b4 h hh_meas hi,
    fun hi => scoring_risk_le_expected_phi_loss DX η hη_meas hη _ b5 h hh_meas hi⟩
