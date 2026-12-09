-- Prove2me | solution 1 for Noba2021.Bridges.earlyExitDominatorVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:32:00.703949+00:00
-- url     : https://prove2.me/submissions/f74d456c-8882-4aa8-b2e9-b7b3b41c6b6f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (hpos : ∀ᵐ ω ∂P, 0<τ ω)
    (H : Ω → ℝ) (hH : Integrable H P) :
    Tendsto (fun t : ℝ≥0 => ∫ ω in {ω | τ ω < (t:WithTop ℝ≥0)}, |H ω| ∂P) (𝓝 0) (𝓝 0) := by
  let A (t : ℝ≥0) := {ω | τ ω < (t:WithTop ℝ≥0)}
  let f (t : ℝ≥0) := (A t).indicator (fun ω => |H ω|)
  have hA (t : ℝ≥0) : MeasurableSet (A t) := measurableSet_lt hτ measurable_const
  have hm (t : ℝ≥0) : AEStronglyMeasurable (f t) P := hH.abs.aestronglyMeasurable.indicator (hA t)
  have hB (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖f t ω‖ ≤ |H ω| := by
    refine Eventually.of_forall (fun ω => ?_)
    by_cases hw : ω∈A t
    · simp [f,hw,Real.norm_eq_abs]
    · simp [f,hw]
  have hPt : ∀ᵐ ω ∂P, Tendsto (fun t => f t ω) (𝓝 (0:ℝ≥0)) (𝓝 (0:ℝ)) := by
    filter_upwards [hpos] with ω ho
    have H' : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t:WithTop ℝ≥0)<τ ω := by
      cases hs : τ ω with
      | top => exact Eventually.of_forall (fun t => hs ▸ WithTop.coe_lt_top t)
      | coe r =>
        have hp : (0:ℝ≥0)<r := by
          rw [hs] at ho
          exact WithTop.coe_lt_coe.mp ho
        exact (gt_mem_nhds hp).mono (fun t ht => hs ▸ WithTop.coe_lt_coe.mpr ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [H'] with t ht
    have hn : ω∉A t := fun h => ht.not_ge (show τ ω≤(t:WithTop ℝ≥0) from h.le)
    simp [f,hn]
  have H' := tendsto_integral_filter_of_dominated_convergence (μ:=P) (F:=f)
    (f:=fun _ : Ω => (0:ℝ)) (fun ω => |H ω|) (Eventually.of_forall hm)
    (Eventually.of_forall hB) hH.abs hPt
  simp_rw [f,integral_indicator (hA _),integral_zero] at H'
  exact H'
