-- Prove2me | solution 1 for FoundationsML.ModelSelection.excess_error_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:43:28.205523+00:00
-- url     : https://prove2.me/submissions/a2f0f473-714a-4789-a706-345eb31916fc

import Mathlib
import Theorems.hex_65.hex_e6.Thm_FoundationsML_ModelSelection_bayes_score_optimal

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (H H' : Set (X → ℝ)) (hH : H.Nonempty) (hsub : H ⊆ H')
    (hmeas : ∀ g ∈ H', Measurable g) (h : X → ℝ) (hh : h ∈ H) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
        (ScoringRisk DX η h - sInf (ScoringRisk DX η '' H)) +
          (sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η)) ∧
      0 ≤ ScoringRisk DX η h - sInf (ScoringRisk DX η '' H) ∧
      0 ≤ sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η) ∧
      sInf (ScoringRisk DX η '' H') - ScoringRisk DX η (BayesScore η) ≤
        sInf (ScoringRisk DX η '' H) - ScoringRisk DX η (BayesScore η) := by
  have hopt := (bayes_score_optimal DX η hη_meas hη).2
  have hbdd' : BddBelow (ScoringRisk DX η '' H') := by
    refine ⟨ScoringRisk DX η (BayesScore η), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hopt g (hmeas g hg)
  have hbdd : BddBelow (ScoringRisk DX η '' H) := hbdd'.mono (Set.image_mono hsub)
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr (csInf_le hbdd ⟨h, hh, rfl⟩)
  · refine sub_nonneg.mpr (le_csInf (hH.image _) ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact hopt g (hmeas g (hsub hg))
  · exact sub_le_sub_right (csInf_le_csInf hbdd' (hH.image _) (Set.image_mono hsub)) _
