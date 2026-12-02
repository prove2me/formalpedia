-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m81_finite_measure_eq_of_positive_laplace_eq_public
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:49:26.087296+00:00
-- url     : https://prove2.me/submissions/6d26fe0e-fbb6-40f0-af31-f9d43aaee4a1

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem _root_.solution
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio (0 : ℝ)) = 0) (hν : ν (Iio (0 : ℝ)) = 0)
    (hL : ∀ s : ℝ, 0 < s →
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-s * x)) ∂μ) =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-s * x)) ∂ν)) :
    μ = ν  := by
  classical
  have key : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, x ≤ 0) →
      AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF id ρ) {z : ℂ | 0 < z.re} := by
    intro ρ _ h
    refine ProbabilityTheory.analyticOnNhd_complexMGF.mono ?_
    intro z hz
    show z.re ∈ interior (ProbabilityTheory.integrableExpSet id ρ)
    refine interior_maximal (s := ProbabilityTheory.integrableExpSet id ρ) (t := Set.Ioi 0) ?_ isOpen_Ioi (show (0:ℝ) < z.re from hz)
    intro t ht
    show Integrable (fun x => Real.exp (t * id x)) ρ
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    simp only [id]
    nlinarith [Set.mem_Ioi.1 ht]
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, x ≤ 0) → ∀ t : ℝ,
      Filter.Tendsto (fun ε : ℝ => ProbabilityTheory.complexMGF id ρ ((ε : ℂ) + t * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ProbabilityTheory.complexMGF id ρ (t * Complex.I))) := by
    intro ρ _ h t
    unfold ProbabilityTheory.complexMGF
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun ε => (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [h] with x hx
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp only [id, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.mul_im,
        Complex.add_im, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re]
      have : 0 < ε := hε
      nlinarith
    · refine Filter.Eventually.of_forall fun x => ?_
      have : Continuous (fun ε : ℝ => Complex.exp (((ε : ℂ) + t * Complex.I) * (id x : ℝ))) := by
        simp only [id]; fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using h2
  set μ' : Measure ℝ := μ.map (fun x : ℝ => -x) with hμ'
  set ν' : Measure ℝ := ν.map (fun x : ℝ => -x) with hν'
  haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map _ _
  have hnonpos : ∀ (ρ : Measure ℝ), ρ (Set.Iio 0) = 0 → ∀ᵐ x ∂(ρ.map (fun x : ℝ => -x)), x ≤ 0 := by
    intro ρ hρ
    rw [ae_map_iff measurable_neg.aemeasurable measurableSet_Iic]
    have := measure_eq_zero_iff_ae_notMem.1 hρ
    filter_upwards [this] with x hx
    simpa using hx
  have hreal : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (s : ℝ),
      ProbabilityTheory.complexMGF id (ρ.map (fun x : ℝ => -x)) (s : ℂ)
        = ((∫ x, Real.exp (-s * x) ∂ρ : ℝ) : ℂ) := by
    intro ρ _ s
    rw [ProbabilityTheory.complexMGF_ofReal]
    unfold ProbabilityTheory.mgf
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp [neg_mul, mul_neg]
  have hLr : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ∀ s : ℝ,
      (∫ x, Real.exp (-s * x) ∂ρ) = (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-s * x)) ∂ρ).toReal := by
    intro ρ _ s
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (by fun_prop)
  have heq : Set.EqOn (ProbabilityTheory.complexMGF id μ') (ProbabilityTheory.complexMGF id ν') {z : ℂ | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (key μ' (hnonpos μ hμ)) (key ν' (hnonpos ν hν))
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_
    rw [Filter.frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, fun n => ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
          have h3 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using h3.const_add 1
        have h5 := (Complex.continuous_ofReal.tendsto (1:ℝ)).comp h0
        rw [Complex.ofReal_one] at h5
        exact h5
      · refine Filter.Eventually.of_forall fun n => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h1
        have h2 : (1 + 1 / ((n : ℝ) + 2) : ℝ) = 1 := by exact_mod_cast h1
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · have hs : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2) := by positivity
      rw [hreal, hreal, hLr, hLr]
      have := hL _ hs
      rw [this]
  have hcf : ∀ t : ℝ, ProbabilityTheory.complexMGF id μ' (t * Complex.I) = ProbabilityTheory.complexMGF id ν' (t * Complex.I) := by
    intro t
    have h1 := hlim μ' (hnonpos μ hμ) t
    have h2 := hlim ν' (hnonpos ν hν) t
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heq (show 0 < ((ε : ℂ) + t * Complex.I).re by simpa using hε)).symm
  have hch : charFun μ' = charFun ν' := by
    funext t
    rw [← ProbabilityTheory.complexMGF_id_mul_I, ← ProbabilityTheory.complexMGF_id_mul_I]
    exact hcf t
  have := Measure.ext_of_charFun hch
  have h3 : μ'.map (fun x : ℝ => -x) = μ := by
    rw [hμ', Measure.map_map measurable_neg measurable_neg]
    simp
  have h4 : ν'.map (fun x : ℝ => -x) = ν := by
    rw [hν', Measure.map_map measurable_neg measurable_neg]
    simp
  rw [← h3, ← h4, this]


