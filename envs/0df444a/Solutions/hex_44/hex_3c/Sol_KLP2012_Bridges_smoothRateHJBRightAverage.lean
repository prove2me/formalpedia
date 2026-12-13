-- Prove2me | solution 1 for KLP2012.Bridges.smoothRateHJBRightAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:31.516705+00:00
-- url     : https://prove2.me/submissions/280fab33-7ca9-43a6-a216-7a77951e3561

import Theorems.hex_99.hex_7e.Thm_Noba2018_Periodic_smooth_one_sided_probability_average
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
import Theorems.hex_57.hex_61.Thm_Noba2018_Periodic_discounted_generator_commutes_with_positive_compact_average
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem truncatedContinuousHalfline (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ t < 0, f t = 0) :
    Measurable f ∧ LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact ⟨hG.measurable.indicator measurableSet_Ici,
    hG.locallyIntegrable.indicator measurableSet_Ici⟩

private theorem integrableShiftOnCompact
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hCont : ContinuousOn f (Ici 0))
    (hzero : ∀ y < 0, f y = 0) : Integrable (fun s => f (x+s)) μ := by
  let B := max 0 (x+b)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hfm.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hC _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hzero _ (lt_of_not_ge h),hC0]

theorem solution (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (q δ ε M : ℝ)
    (he : 0<ε) (hf : ∀ t,0≤f t ∧ f t≤M)
    (hfz : ∀ t<0,f t=0) (hfC : ContinuousOn f (Ici 0))
    (hfS : KLP2012.SufficientlySmooth X f)
    (hH : KLP2012.generatorHJB X q δ f) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℝ), IsProbabilityMeasure μ ∧
       (∀ᵐ s ∂μ, s∈Icc ε (2*ε)) ∧ (∀ t,g t=∫ s,f (t+s) ∂μ) ∧
       ContDiff ℝ 2 g ∧ (∀ t,0≤g t ∧ g t≤M) ∧ (∀ t≤-(3*ε),g t=0) ∧
       (∀ t≥0, ∀ r∈Icc 0 δ,discountedGenerator X q g t-r*deriv g t+r≤0) := by
  obtain ⟨hfM,hLoc⟩ := truncatedContinuousHalfline f hfC hfz
  obtain ⟨μ,hP,hμ,hCD⟩ := Noba2018.Periodic.smooth_one_sided_probability_average ε he f hLoc
  letI : IsProbabilityMeasure μ := hP
  let g (t : ℝ) := ∫ s,f (t+s) ∂μ
  have hG (t : ℝ) : g t=∫ s,f (t+s) ∂μ := rfl
  have hI (t : ℝ) : Integrable (fun s=>f (t+s)) μ :=
    integrableShiftOnCompact μ ε (2*ε) t hμ f hfM hfC hfz
  refine ⟨μ,g,hP,hμ,hG,hCD,?_,?_,?_⟩
  · intro t
    refine ⟨integral_nonneg (fun s=>(hf (t+s)).1),?_⟩
    simpa only [g,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      integral_mono (hI t) (integrable_const M) (fun s=>(hf (t+s)).2)
  · intro t ht
    apply integral_eq_zero_of_ae
    filter_upwards [hμ] with s hs
    exact hfz _ (by linarith [hs.2])
  · intro t ht r hr
    have hpos : 0<t+ε := by linarith
    have hab : ε≤2*ε := by linarith
    have ⟨_,hi,hg⟩ := discounted_generator_commutes_with_positive_compact_average X μ ε (2*ε) t q
      hab hμ hpos f hfM hfz hfC hfS g hG
    have hf1 : ContDiffOn ℝ 1 f (Ioi 0) := by
      by_cases hv : X.BoundedVariation
      · exact hfS.1 hv
      · exact (hfS.2 hv).of_le (by decide)
    have hd := deriv_positive_compact_average μ ε (2*ε) t hμ hpos f hf1
    have hgF : g = fun y => ∫ s,f (y+s) ∂μ := rfl
    have hder : deriv g t=∫ s,deriv f (t+s) ∂μ := by simpa only [hgF] using hd
    rw [hg,hder]
    have H : (∫ s,discountedGenerator X q f (t+s)-r*deriv f (t+s)+r ∂μ) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hμ] with s hs
      exact hH (t+s) (by linarith [hs.1]) r hr.1 hr.2
    have hdc : ContinuousOn (deriv f) (Icc (t+ε) (t+2*ε)) :=
      (hf1.deriv_of_isOpen (m:=0) isOpen_Ioi (by decide)).continuousOn.mono (fun z hz=>hpos.trans_le hz.1)
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
    have hId : Integrable (fun s=>deriv f (t+s)) μ := by
      apply Integrable.of_bound ((measurable_deriv f).comp (measurable_const.add measurable_id)).aestronglyMeasurable K
      filter_upwards [hμ] with s hs
      exact hK (t+s) (show t+s∈Icc (t+ε) (t+2*ε) from ⟨add_le_add le_rfl hs.1,add_le_add le_rfl hs.2⟩)
    have hI' : Integrable (fun s=>r*deriv f (t+s)) μ := hId.const_mul _
    have hIB : Integrable (fun s=>discountedGenerator X q f (t+s)-r*deriv f (t+s)) μ := hi.sub hI'
    rw [integral_add hIB (integrable_const r),integral_sub hi hI',integral_const_mul,
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H
    exact H
