-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_loss_risk_plus_bayes_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:42.604401+00:00
-- url     : https://prove2.me/submissions/e63a26f8-14bf-4e62-a1fe-dc31b30a495c

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_e1.hex_20.Thm_FoundationsML_ModelSelection_hinge_loss_excess_error_closed_form

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX ∧
      ScoringRisk DX η h + ScoringRisk DX η (BayesScore η) ≤
        ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h := by
  have hR : ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX := by
    unfold ScoringRisk BayesScore
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : η x - 1 / 2 < 0
    · have : ¬ (η x - 1 / 2 ≥ 0) := not_le.mpr hx
      rw [if_pos hx, if_neg this, min_eq_left (by linarith)]
      ring
    · have : η x - 1 / 2 ≥ 0 := not_lt.mp hx
      rw [if_neg hx, if_pos this, min_eq_right (by linarith)]
      ring
  refine ⟨hR, ?_⟩
  have key := hinge_loss_excess_error_closed_form DX η hη_meas hη h hh_meas hh_int
  have hm : Measurable (fun x => min (η x) (1 - η x)) := hη_meas.min (measurable_const.sub hη_meas)
  have hmi : Integrable (fun x => min (η x) (1 - η x)) DX := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := (hη x).1
    have h1 := (hη x).2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 (by linarith))]
    exact (min_le_left _ _).trans h1
  have h2 : ∫ x, 2 * min (η x) (1 - η x) ∂DX = 2 * ∫ x, min (η x) (1 - η x) ∂DX :=
    integral_const_mul 2 _
  rw [h2, ← hR] at key
  linarith
