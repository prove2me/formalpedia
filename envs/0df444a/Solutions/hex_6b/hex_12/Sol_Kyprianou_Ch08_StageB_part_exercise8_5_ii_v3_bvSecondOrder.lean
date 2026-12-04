-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrder
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T11:30:50.033198+00:00
-- url     : https://prove2.me/submissions/fd79ed21-9d93-4c76-aae0-ca56965f0254

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (ν : Measure ℝ),
  ν (Set.Iio (0 : ℝ)) < ⊤ →
  Tendsto
    (fun β : ℝ => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
    atTop (𝓝 (-(ν (Set.Iio (0 : ℝ))).toReal)) := by
  intro ν hν
  have hfin : IsFiniteMeasure (ν.restrict (Set.Iio (0 : ℝ))) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI := hfin
  have hmeas : ∀ β : ℝ, AEStronglyMeasurable (fun y : ℝ => Real.exp (β * y) - 1)
      (ν.restrict (Set.Iio (0 : ℝ))) := by
    intro β
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
      measurable_const).aestronglyMeasurable
  have hbound : ∀ᶠ β in atTop, ∀ᵐ y ∂(ν.restrict (Set.Iio (0 : ℝ))),
      ‖Real.exp (β * y) - 1‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iio] with y hy
    have hy0 : y < 0 := hy
    have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hy0.le
    have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
    have h3 : 0 < Real.exp (β * y) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
    linarith
  have hlim : ∀ᵐ y ∂(ν.restrict (Set.Iio (0 : ℝ))),
      Tendsto (fun β : ℝ => Real.exp (β * y) - 1) atTop (𝓝 (-1 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iio] with y hy
    have hy0 : y < 0 := hy
    have htop : Tendsto (fun β : ℝ => β * y) atTop atBot := by
      have h1 : Tendsto (fun β : ℝ => (-y) * β) atTop atTop :=
        tendsto_id.const_mul_atTop (neg_pos.2 hy0)
      have h2 := tendsto_neg_atTop_atBot.comp h1
      exact Tendsto.congr (fun β => by simp only [Function.comp_apply]; ring) h2
    have hexp : Tendsto (fun β : ℝ => Real.exp (β * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp htop
    have hsub : Tendsto (fun β : ℝ => Real.exp (β * y) - 1) atTop (𝓝 (0 - 1)) :=
      hexp.sub tendsto_const_nhds
    simpa using hsub
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := ν.restrict (Set.Iio (0 : ℝ))) (l := atTop)
    (F := fun β y : ℝ => Real.exp (β * y) - 1) (f := fun _ : ℝ => (-1 : ℝ))
    (bound := fun _ : ℝ => (1 : ℝ)) (Filter.Eventually.of_forall hmeas) hbound (integrable_const (1 : ℝ)) hlim
  have hval : (∫ _y : ℝ, (-1 : ℝ) ∂(ν.restrict (Set.Iio (0 : ℝ)))) =
      -(ν (Set.Iio (0 : ℝ))).toReal := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ]
    simp
  rwa [hval] at hDCT
