-- Prove2me | solution 1 for PrescAnalytics.KNN.condKernel_lebesgue_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:32.482525+00:00
-- url     : https://prove2.me/submissions/2bbdd96f-7913-4bd6-b249-478450931d89

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics.KNN

theorem solution {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst),
      Integrable g (μ.condKernel x) ∧
      (∀ r : ℝ, 0 < r → 0 < (μ.map Prod.fst) (Metric.closedBall x r)) ∧
      Tendsto (fun r : ℝ => (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ) /
          ((μ.map Prod.fst) (Metric.closedBall x r)).toReal)
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂(μ.condKernel x))) := by
  have hfst : μ.map Prod.fst = μ.fst := rfl
  rw [hfst]
  set m : EuclideanSpace ℝ (Fin dx) → ℝ≥0∞ :=
    fun x => ∫⁻ y, ENNReal.ofReal (g y) ∂(μ.condKernel x) with hm_def
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
      ENNReal.ofReal (g p.2)) := (hg_meas.comp measurable_snd).ennreal_ofReal
  have hm_meas : Measurable m := (hg_meas.ennreal_ofReal).lintegral_kernel
  -- set integrals
  have hset : ∀ s, MeasurableSet s →
      ∫⁻ p in Prod.fst ⁻¹' s, ENNReal.ofReal (g p.2) ∂μ = ∫⁻ x in s, m x ∂μ.fst := by
    intro s hs
    have := Measure.setLIntegral_condKernel_univ_right (ρ := μ) hF hs
    rw [this, Set.prod_univ]
  have htot : ∫⁻ x, m x ∂μ.fst ≠ ∞ := by
    have := hset Set.univ MeasurableSet.univ
    rw [Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at this
    rw [← this]
    exact hg_int.lintegral_lt_top.ne
  have hdiff := (Besicovitch.vitaliFamily μ.fst).ae_tendsto_lintegral_div' hm_meas htot
  have hpos := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ.fst
    (s := Set.univ) MeasurableSet.univ
  have hint := (hg_int.condKernel_ae (ρ := μ))
  have hfin : ∀ᵐ x ∂μ.fst, m x < ∞ := ae_lt_top hm_meas htot
  filter_upwards [hdiff, hpos, hint, hfin] with x hx1 hx2 hx3 hx4
  have hgi : Integrable g (μ.condKernel x) := hx3
  refine ⟨hgi, ?_, ?_⟩
  · intro r hr
    simp only [Set.univ_inter, Set.indicator_univ, Pi.one_apply] at hx2
    by_contra h0
    push Not at h0
    have h0' : μ.fst (Metric.closedBall x r) = 0 := le_antisymm h0 bot_le
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), μ.fst (Metric.closedBall x s) / μ.fst (Metric.closedBall x s) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have : μ.fst (Metric.closedBall x s) = 0 :=
        measure_mono_null (Metric.closedBall_subset_closedBall hs.2.le) h0'
      simp [this]
    have hlim := tendsto_nhds_unique (hx2.congr' hev) tendsto_const_nhds
    exact one_ne_zero hlim
  · have hx1' := hx1.comp (Besicovitch.tendsto_filterAt μ.fst x)
    have hlimr := (ENNReal.tendsto_toReal hx4.ne).comp hx1'
    have hgx : ∫ y, g y ∂(μ.condKernel x) = (m x).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable]
    rw [hgx]
    refine hlimr.congr' (Eventually.of_forall fun r => ?_)
    simp only [Function.comp_apply, ENNReal.toReal_div]
    congr 1
    rw [← hset _ Metric.isClosed_closedBall.measurableSet,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) =>
          hg_nn p.2)) (hg_meas.comp measurable_snd).aestronglyMeasurable]
