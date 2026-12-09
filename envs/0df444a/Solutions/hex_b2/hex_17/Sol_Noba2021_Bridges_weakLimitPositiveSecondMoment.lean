-- Prove2me | solution 1 for Noba2021.Bridges.weakLimitPositiveSecondMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:06.136034+00:00
-- url     : https://prove2.me/submissions/ea9155a1-3463-42c3-9353-5cd84dcfd542

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 μ)) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0≤f x)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : ∀ i, ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ν i:Measure ℝ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(μ:Measure ℝ))≤B ∧
    Integrable f (μ:Measure ℝ) ∧ (∀ i, Integrable f (ν i:Measure ℝ)) := by
  have H := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(μ:Measure ℝ)) (μs:=fun n => (ν n:Measure ℝ)) (hf.pow 2)
    (fun x => sq_nonneg (f x)) (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG)
  have he : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(μ:Measure ℝ))≤B :=
    H.trans (liminf_le_of_frequently_le' (Frequently.of_forall h))
  have hI (ρ : ProbabilityMeasure ℝ)
      (j : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ρ:Measure ℝ))≤B) :
      Integrable f (ρ:Measure ℝ) := by
    refine ⟨hf.measurable.aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂(ρ:Measure ℝ))<⊤
    have H' (x : ℝ) : ‖f x‖ₑ≤ENNReal.ofReal ((f x)^2)+1 := by
      rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hn x),← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f x-1/2)])
    refine (lintegral_mono H').trans_lt ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨j.trans_lt hB,ENNReal.one_lt_top⟩
  exact ⟨he,hI μ he,fun i => hI (ν i) (h i)⟩
