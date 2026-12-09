-- Prove2me | solution 1 for Noba2021.Bridges.shrinkingJumpCutoffIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:55.730563+00:00
-- url     : https://prove2.me/submissions/f53528a4-1619-4bf9-8101-7cb01e0ce0c6

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure ℝ) (f : ℝ → E) (hf : Integrable f ν) (h0 : f 0=0) :
    Tendsto (fun n : ℕ => ∫ z in {z : ℝ | 1/((n:ℝ)+1)≤|z|},f z ∂ν)
      atTop (𝓝 (∫ z, f z ∂ν)) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  let A (n : ℕ) := {z : ℝ | δ n≤|z|}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const measurable_abs
  have hp (z : ℝ) : Tendsto (fun n => (A n).indicator f z) atTop (𝓝 (f z)) := by
    by_cases hz : z=0
    · subst z
      simp only [indicator_apply,h0,ite_self]
      exact tendsto_const_nhds
    · have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hB := hδ.eventually (gt_mem_nhds (abs_pos.mpr hz))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hB] with n hn
      exact (indicator_of_mem (show z∈A n from hn.le) f).symm
  have H := tendsto_integral_of_dominated_convergence (f:=f) (fun z => ‖f z‖)
    (fun n => hf.aestronglyMeasurable.indicator (hA n)) hf.norm
    (fun n => Eventually.of_forall (fun z => by
      by_cases hz : z∈A n
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz,norm_zero]; exact norm_nonneg _))
    (Eventually.of_forall hp)
  simpa only [integral_indicator (hA _)] using H
