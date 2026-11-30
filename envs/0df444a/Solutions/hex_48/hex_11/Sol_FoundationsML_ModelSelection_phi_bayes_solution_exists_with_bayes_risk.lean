-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_bayes_solution_exists_with_bayes_risk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:28:24.877217+00:00
-- url     : https://prove2.me/submissions/a264e99c-0ac1-4ed1-93ff-f96e0686ebdb

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_70.hex_5e.Thm_FoundationsML_ModelSelection_phi_bayes_solution_measurable_selection
import Theorems.hex_34.hex_25.Thm_FoundationsML_ModelSelection_phi_minimizer_bayes_risk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (hmono : Monotone Φ)
    (d : ℝ) (hΦdiff : HasDerivAt Φ d 0) (hd : 0 < d)
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      (∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u) ∧
      ScoringRisk DX η g = ScoringRisk DX η (BayesScore η) := by
  obtain ⟨g, hg, hmin⟩ := phi_bayes_solution_measurable_selection η hη_meas hη Φ hΦ hmono hex
  exact ⟨g, hg, hmin, phi_minimizer_bayes_risk DX η hη_meas (fun x => ⟨(hη x).1.le, (hη x).2.le⟩)
    Φ hΦ d hΦdiff hd g hg hmin⟩
