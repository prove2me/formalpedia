-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneNonnegativeIntervals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.748903+00:00
-- url     : https://prove2.me/submissions/48630f25-e5b0-4ae1-ab97-359447e8fb42

import Mathlib

open MeasureTheory Set Filter
noncomputable section

theorem solution (W : ℝ → ℝ) (hW : Measurable W) (hm : Monotone W)
    (hn : ∀ x, 0 ≤ W x) (h0 : ∀ x < 0, W x = 0) :
    (∀ a b : ℝ, IntervalIntegrable W volume a b) ∧
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → (∫ y in a..b,W y) = ∫ y in (0 : ℝ)..b,W y) := by
  have hI (a b : ℝ) : IntervalIntegrable W volume a b := by
    rw [intervalIntegrable_iff]
    haveI : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (uIoc_subset_uIcc : uIoc a b ⊆ uIcc a b)).trans_lt measure_Icc_lt_top⟩
    refine (integrable_const (W (max a b))).mono' hW.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc (μ := volume)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (hn y)]
    exact hm hy.2
  refine ⟨hI,fun a b ha hb => ?_⟩
  have hZ : (∫ y in a..(0 : ℝ),W y) = 0 := by
    rw [intervalIntegral.integral_of_le ha,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc
      _ = ∫ y in Ioo a 0,(0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo (fun y hy => h0 y hy.2)
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI a 0) (hI 0 b),hZ,zero_add]
