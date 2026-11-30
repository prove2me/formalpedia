-- Prove2me | solution 1 for FoundationsML.ModelSelection.bayes_score_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:27.429183+00:00
-- url     : https://prove2.me/submissions/acc13444-4e36-4f5c-90de-2c0cb8af0afc

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection.BOPTAux

lemma integrable_risk {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh : Measurable h) :
    Integrable (fun x => η x * (if h x < 0 then (1 : ℝ) else 0) +
      (1 - η x) * (if h x ≥ 0 then (1 : ℝ) else 0)) DX := by
  have m1 : Measurable (fun x => if h x < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hh measurable_const) measurable_const measurable_const
  have m2 : Measurable (fun x => if h x ≥ 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hh) measurable_const measurable_const
  refine Integrable.of_bound ((hη_meas.mul m1).add ((measurable_const.sub hη_meas).mul m2)).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  obtain ⟨h0, h1⟩ := hη x
  rw [Real.norm_eq_abs, abs_le]
  split_ifs with ha hb hb <;> constructor <;> linarith

lemma pointwise_bayes (η : ℝ) :
    η * (if η - 1 / 2 < 0 then (1 : ℝ) else 0) + (1 - η) * (if η - 1 / 2 ≥ 0 then (1 : ℝ) else 0)
      = min η (1 - η) := by
  by_cases hc : η - 1 / 2 < 0
  · rw [if_pos hc, if_neg (not_le.mpr hc), min_eq_left (by linarith)]; ring
  · rw [if_neg hc, if_pos (not_lt.mp hc), min_eq_right (by linarith)]; ring

lemma pointwise_le (η u : ℝ) :
    min η (1 - η) ≤
      η * (if u < 0 then (1 : ℝ) else 0) + (1 - η) * (if u ≥ 0 then (1 : ℝ) else 0) := by
  by_cases hc : u < 0
  · rw [if_pos hc, if_neg (not_le.mpr hc)]; simp
  · rw [if_neg hc, if_pos (not_lt.mp hc)]; simp

end FoundationsML.ModelSelection.BOPTAux

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX ∧
      ∀ h : X → ℝ, Measurable h → ScoringRisk DX η (BayesScore η) ≤ ScoringRisk DX η h := by
  have hB : ScoringRisk DX η (BayesScore η) = ∫ x, min (η x) (1 - η x) ∂DX := by
    unfold ScoringRisk BayesScore
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => BOPTAux.pointwise_bayes (η x)))
  refine ⟨hB, fun h hh => ?_⟩
  rw [hB]
  unfold ScoringRisk
  refine integral_mono ?_ (BOPTAux.integrable_risk DX η hη_meas hη h hh)
    (fun x => BOPTAux.pointwise_le (η x) (h x))
  refine Integrable.of_bound (hη_meas.min (measurable_const.sub hη_meas)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => ?_))
  obtain ⟨h0, h1⟩ := hη x
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_trans (by norm_num) (le_min h0 (by linarith))
  · exact le_trans (min_le_left _ _) h1
