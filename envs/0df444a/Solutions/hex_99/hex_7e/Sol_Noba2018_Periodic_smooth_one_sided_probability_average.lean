-- Prove2me | solution 1 for Noba2018.Periodic.smooth_one_sided_probability_average
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:24:07.228565+00:00
-- url     : https://prove2.me/submissions/89ff8030-3015-47cd-bb76-e149d03ba60a

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- There is a smooth probability average supported strictly to the right of
zero and contained in [ε,2ε]. Its action on any locally integrable f is smooth
on all of ℝ. -/
theorem solution (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ u ∂μ, u ∈ Icc ε (2*ε)) ∧
      ContDiff ℝ 2 (fun x => ∫ u, f (x+u) ∂μ) := by
  let b : ContDiffBump ((3/2 : ℝ)*ε) :=
    ⟨ε/4, ε/2, by positivity, by linarith⟩
  let η := b.normed (volume : Measure ℝ)
  let μ := (volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (η u))
  have hη : Continuous η := b.continuous_normed
  have hn : ∀ u, 0 ≤ η u := b.nonneg_normed
  have hηsupp : Function.support η ⊆ Icc ε (2*ε) := by
    intro u hu
    have hh : u ∈ Metric.ball ((3/2 : ℝ)*ε) (ε/2) := by
      rwa [← b.support_normed_eq (μ := (volume : Measure ℝ))]
    have h := abs_lt.1 (by simpa only [Metric.mem_ball, Real.dist_eq] using hh : |u-(3/2)*ε| < ε/2)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all _ hn), b.integral_normed]
    simp⟩
  have hμ : ∀ᵐ u ∂μ, u ∈ Icc ε (2*ε) := by
    rw [ae_iff]
    change μ (Icc ε (2*ε))ᶜ = 0
    unfold μ
    rw [withDensity_apply _ measurableSet_Icc.compl]
    apply lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hη.measurable) |>.2
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with u hu
    have hz : η u = 0 := Function.notMem_support.1 (fun h => hu (hηsupp h))
    simp [hz]
  let φ := fun u : ℝ => η (-u)
  have hφ : ContDiff ℝ 2 φ := b.contDiff_normed.comp contDiff_neg
  have hφc : HasCompactSupport φ :=
    b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.neg ℝ)
  let d : ℝ → ℝ := φ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] f
  have hd : ContDiff ℝ 2 d := hφc.contDiff_convolution_left (lsmul ℝ ℝ) hφ hf
  have he (x : ℝ) : (∫ u, f (x+u) ∂μ) = d x := by
    change (∫ u, f (x+u) ∂((volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ η))) = d x
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hη.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    rw [← integral_neg_eq_self]
    simp [d, MeasureTheory.convolution, φ, sub_eq_add_neg, lsmul_apply]
  exact ⟨μ,hprob,hμ,by simpa only [he] using hd⟩
