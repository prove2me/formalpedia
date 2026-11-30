-- Prove2me | solution 1 for FoundationsML.ModelSelection.excess_error_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:52.586696+00:00
-- url     : https://prove2.me/submissions/dd69bd33-6dac-4be2-ab99-ad32a7bf0f17

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection.EXIDAux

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

end FoundationsML.ModelSelection.EXIDAux

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
      2 * ∫ x, |BayesScore η x| *
        (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0) then (1 : ℝ) else 0)
        ∂DX := by
  have hb : Measurable (BayesScore η) := by
    unfold BayesScore; exact hη_meas.sub measurable_const
  unfold ScoringRisk
  rw [← integral_sub (EXIDAux.integrable_risk DX η hη_meas hη h hh_meas)
    (EXIDAux.integrable_risk DX η hη_meas hη _ hb), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [BayesScore]
  obtain ⟨h0, h1⟩ := hη x
  by_cases ha : h x < 0 <;> by_cases hc : η x < 2⁻¹
  · have h2 : ¬ (2⁻¹ ≤ η x) := not_le.2 hc
    have h3 : ¬ (0 ≤ h x) := not_le.2 ha
    have h4 : η x - 1 / 2 < 0 := by linarith
    rw [abs_of_neg h4]; simp [ha, hc, h2, h3]
  · have h2 : 2⁻¹ ≤ η x := not_lt.1 hc
    have h3 : ¬ (0 ≤ h x) := not_le.2 ha
    have h4 : 0 ≤ η x - 1 / 2 := by linarith
    rw [abs_of_nonneg h4]; simp [ha, hc, h2, h3]; ring
  · have h2 : ¬ (2⁻¹ ≤ η x) := not_le.2 hc
    have h3 : 0 ≤ h x := not_lt.1 ha
    have h4 : η x - 1 / 2 < 0 := by linarith
    rw [abs_of_neg h4]; simp [ha, hc, h2, h3]; ring
  · have h2 : 2⁻¹ ≤ η x := not_lt.1 hc
    have h3 : 0 ≤ h x := not_lt.1 ha
    simp [ha, hc, h2, h3]
