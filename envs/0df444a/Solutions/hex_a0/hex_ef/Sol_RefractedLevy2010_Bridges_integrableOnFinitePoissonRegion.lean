-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integrableOnFinitePoissonRegion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:45:54.124025+00:00
-- url     : https://prove2.me/submissions/fea3d8c3-a10b-48fc-861d-b31221ceda4a

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Theorems.hex_3f.hex_79.Thm_RefractedLevy2010_Bridges_finitePoissonRegionSupport

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem solution {Ω E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K J ω A < ⊤)
    (f : E → ℝ) (hf : Measurable f) :
    IntegrableOn f A (poissonRandomMeasure K J ω) := by
  classical
  let M := poissonRandomMeasure K J ω
  let N := M.restrict A
  haveI : IsFiniteMeasure N := ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
  obtain ⟨S,hS⟩ := RefractedLevy2010.Bridges.finitePoissonRegionSupport K J ω A hA hFin
  let C := ∑ x ∈ S, |f x|
  have hS' : ∀ᵐ x ∂N, x ∈ (S : Set E) := by
    apply ae_iff.mpr
    change N ((S : Set E)ᶜ)=0
    rw [Measure.restrict_apply S.finite_toSet.measurableSet.compl]
    simpa only [inter_comm,sdiff_eq] using hS
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [hS'] with x hx
  rw [Real.norm_eq_abs]
  change |f x| ≤ ∑ y ∈ S,|f y|
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) hx
