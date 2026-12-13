-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integrableTailLimitZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:10.051268+00:00
-- url     : https://prove2.me/submissions/6be0d0da-c799-4c32-b8d5-6f285d995857

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution (f : ℝ → ℝ) (b L : ℝ) (hI : IntegrableOn f (Ioi b))
    (hL : Tendsto f atTop (𝓝 L)) : L=0 := by
  by_contra h
  have hLp : 0 < |L| := abs_pos.mpr h
  have hAbs : Tendsto (fun x=>|f x|) atTop (𝓝 |L|) :=
    continuous_abs.continuousAt.tendsto.comp hL
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((tendsto_order.mp hAbs).1 (|L|/2) (by linarith))
  let c := max a b
  have hi : IntegrableOn f (Ioi c) := hI.mono_set (Ioi_subset_Ioi (le_max_right _ _))
  have hsmall : IntegrableOn (fun _ : ℝ => |L|/2) (Ioi c) := by
    apply hi.abs.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with x hx
    have hx' : a≤x := (le_max_left a b).trans hx.le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤|L|/2)]
    exact (ha x hx').le
  have H := (integrable_const_iff (c := |L|/2) (μ := (volume : Measure ℝ).restrict (Ioi c))).mp hsmall
  rcases H with H|H
  · linarith
  · have hh : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioi c)) := H
    have H' := hh.measure_univ_lt_top
    rw [Measure.restrict_apply_univ,Real.volume_Ioi] at H'
    exact lt_irrefl _ H'
