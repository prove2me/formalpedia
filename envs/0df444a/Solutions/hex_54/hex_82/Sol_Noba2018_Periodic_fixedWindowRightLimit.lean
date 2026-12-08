-- Prove2me | solution 1 for Noba2018.Periodic.fixedWindowRightLimit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:08:45.515026+00:00
-- url     : https://prove2.me/submissions/77bc2c72-5b9e-471f-a32f-79ed9bb84dee

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Continuity from the right of a fixed convolution window, including the
boundary where the shifted scale argument reaches zero. -/

theorem solution (V D : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hV : Measurable V) (hD : Measurable D)
    (hVc : ContinuousOn V (Ici 0)) (hI : IntervalIntegrable D volume 0 b) :
    Tendsto (fun y => ∫ u in (0 : ℝ)..b,V (y-u)*D u) (𝓝[>] b)
      (𝓝 (∫ u in (0 : ℝ)..b,V (b-u)*D u)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b + 1)).exists_bound_of_continuousOn
    (hVc.mono Set.Icc_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] b, y ∈ Set.Ioo b (b + 1) := Ioo_mem_nhdsGT (lt_add_one b)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => M * ‖D u‖)
  · exact Filter.Eventually.of_forall (fun y =>
      (((hV.comp (measurable_const.sub measurable_id)).mul hD).aestronglyMeasurable))
  · filter_upwards [hev] with y hy
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hb] at hu
    have h1 : y - u ∈ Set.Icc (0:ℝ) (b + 1) := ⟨by linarith [hu.2, hy.1], by linarith [hu.1, hy.2]⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ h1) (norm_nonneg _)
  · exact (hI.norm).const_mul M
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hb] at hu
    have hc : ContinuousWithinAt V (Set.Ici 0) (b - u) := hVc (b - u) (by simp; linarith [hu.2])
    have ht : Tendsto (fun y : ℝ => y - u) (𝓝[>] b) (𝓝[Set.Ici 0] (b - u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨((continuous_id.sub continuous_const).tendsto' b (b - u) rfl).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      show (0:ℝ) ≤ y - u
      have : b < y := hy
      linarith [hu.2]
    exact (hc.tendsto.comp ht).mul_const _
