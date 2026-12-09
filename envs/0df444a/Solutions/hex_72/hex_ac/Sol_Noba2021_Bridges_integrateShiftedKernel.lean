-- Prove2me | solution 1 for Noba2021.Bridges.integrateShiftedKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:47:24.531889+00:00
-- url     : https://prove2.me/submissions/acca6e80-de03-410c-a423-88cc096505f7

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (hg : Measurable g) (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y : ℝ, g y * (∫ t in 0..x, f (t-y))) =
      ∫ t in 0..x, ∫ z : ℝ, f z * g (t-z) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  let H (t y : ℝ) := g y * f (t-y)
  letI : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable (Function.uncurry H) :=
    (hg.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))
  have hpv (t : ℝ) : MeasurePreserving (fun y : ℝ => t-y) volume volume := by
    have hn : MeasurePreserving (fun y : ℝ => -y) volume volume :=
      ⟨measurable_neg, by simp⟩
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume t).comp hn
  have hi (t : ℝ) : Integrable (fun y => f (t-y)) :=
    ((hpv t).integrable_comp (hfi.aestronglyMeasurable)).2 hfi
  have hnorm (t : ℝ) :
      (∫ y : ℝ, ‖H t y‖) ≤ C * ∫ z : ℝ, ‖f z‖ := by
    have H₁ := (hi t).bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
    have H₂ := (hi t).norm.const_mul C
    have h := integral_mono H₁.norm H₂ (fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
    rw [integral_const_mul,
      (hpv t).integral_comp (MeasurableEquiv.subLeft t).measurableEmbedding
        (fun z => ‖f z‖)] at h
    exact h
  have hp : Integrable (Function.uncurry H) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun t => (hi t).bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall hC)),?_⟩
    refine (integrable_const (C * ∫ z : ℝ, ‖f z‖)).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right' ?_
    exact Eventually.of_forall (fun t => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hnorm t)
  simp_rw [intervalIntegral.integral_of_le hx]
  change (∫ y : ℝ, g y * (∫ t, f (t-y) ∂μ)) =
    ∫ t, (∫ z : ℝ, f z * g (t-z)) ∂μ
  simp_rw [← integral_const_mul]
  change (∫ y : ℝ, ∫ t, H t y ∂μ) = _
  rw [← integral_integral_swap hp]
  apply integral_congr_ae
  refine Eventually.of_forall (fun t => ?_)
  let G (z : ℝ) := f z * g (t-z)
  have he : (fun y => H t y) = fun y => G (t-y) := funext (fun y => by
    simp only [H,G,sub_sub_cancel,mul_comm])
  change (∫ y : ℝ, H t y) = ∫ z : ℝ, G z
  rw [he]
  exact (hpv t).integral_comp
    (MeasurableEquiv.subLeft t).measurableEmbedding G
