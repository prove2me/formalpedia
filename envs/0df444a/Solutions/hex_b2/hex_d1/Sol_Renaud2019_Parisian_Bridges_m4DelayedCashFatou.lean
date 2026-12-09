-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4DelayedCashFatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:51:05.635902+00:00
-- url     : https://prove2.me/submissions/74af002d-24c8-4461-9d10-2dffc7539e92

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- If delayed payment clocks converge and their time-wise weights
dominate the weights of the original policy, then the original
integrated cash is no greater than the liminf of the delayed cash. -/
theorem solution {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (T : E → ℝ≥0∞) (Tn : ℕ → E → ℝ≥0∞)
    (d : E → ℝ≥0 → ℝ≥0∞) (dn : ℕ → E → ℝ≥0 → ℝ≥0∞)
    (hT : ∀ z, Tendsto (fun n => Tn n z) atTop (𝓝 (T z)))
    (hd : ∀ z, Continuous (d z))
    (hD : ∀ n z u, d z u ≤ dn n z u)
    (hm : ∀ n, Measurable (fun z => if Tn n z < ⊤ then dn n z (Tn n z).toNNReal else 0)) :
    (∫⁻ z, if T z < ⊤ then d z (T z).toNNReal else 0 ∂μ) ≤
      liminf (fun n => ∫⁻ z, if Tn n z < ⊤ then dn n z (Tn n z).toNNReal else 0 ∂μ) atTop := by
  let F (n : ℕ) (z : E) := if Tn n z < ⊤ then dn n z (Tn n z).toNNReal else 0
  apply le_trans _ (lintegral_liminf_le hm)
  apply lintegral_mono
  intro z
  change (if T z < ⊤ then d z (T z).toNNReal else 0) ≤ liminf (fun n => F n z) atTop
  by_cases h : T z < ⊤
  swap
  · rw [if_neg h]; exact zero_le
  have H := (ENNReal.tendsto_toNNReal h.ne).comp (hT z)
  have hc : Tendsto (fun n => d z (Tn n z).toNNReal) atTop (𝓝 (d z (T z).toNNReal)) :=
    (hd z).continuousAt.tendsto.comp H
  rw [if_pos h,←hc.liminf_eq]
  have he : ∀ᶠ n in atTop, d z (Tn n z).toNNReal ≤ F n z := by
    filter_upwards [(hT z).eventually (Iio_mem_nhds h)] with n hn
    change Tn n z < ⊤ at hn
    simpa only [F,if_pos hn] using hD n z (Tn n z).toNNReal
  exact liminf_le_liminf he (Filter.isBoundedUnder_of ⟨0,fun _ => zero_le⟩)
    (Filter.isCoboundedUnder_ge_of_le _ (fun _ => le_top))
