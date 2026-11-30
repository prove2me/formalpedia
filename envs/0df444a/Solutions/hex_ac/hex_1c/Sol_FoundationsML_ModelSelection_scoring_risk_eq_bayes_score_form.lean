-- Prove2me | solution 1 for FoundationsML.ModelSelection.scoring_risk_eq_bayes_score_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:34:26.150233+00:00
-- url     : https://prove2.me/submissions/b0b7092c-fdc5-4b62-bd58-3bd59d9339e4

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) (η : X → ℝ) (h : X → ℝ) :
    ScoringRisk DX η h =
      ∫ x, (2 * BayesScore η x * (if h x < 0 then (1 : ℝ) else 0) + (1 - η x)) ∂DX := by
  unfold ScoringRisk BayesScore
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : h x < 0
  · simp only [hx, if_true, not_le.mpr hx, if_false]; ring
  · simp only [hx, if_false, not_lt.mp hx, if_true]; ring
