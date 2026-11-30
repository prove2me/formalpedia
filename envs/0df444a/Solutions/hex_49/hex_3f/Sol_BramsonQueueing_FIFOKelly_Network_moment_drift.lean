-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Network.moment_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:02:44.478802+00:00
-- url     : https://prove2.me/submissions/e1bb0b55-bbbc-47a3-9503-068d263c3314

import Theorems.hex_26.hex_21.Thm_BramsonQueueing_FIFOKelly_Trace_qn_equations
import Theorems.hex_d9.hex_8c.Thm_BramsonQueueing_FIFOKelly_Trace_qn_fifo
import Theorems.hex_41.hex_30.Thm_BramsonQueueing_FIFOKelly_Renewal_network_moment
import Theorems.hex_fa.hex_7f.Thm_BramsonQueueing_FIFOKelly_FluidLimit_fifo_associated
import Theorems.hex_02.hex_43.Thm_BramsonQueueing_FIFOKelly_Drift_drift_of_fluid_stable
import Theorems.hex_fb.hex_89.Thm_BramsonQueueing_FIFOKelly_fifo_fluid_stability

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) (hf : FIFOdiscipline N) (hk : KellyType N.parameters)
    (hs : Subcritical N.parameters) :
    (∃ b : ℝ, 0 ≤ b ∧ ∀ (x : S) (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal (nsize N x + b * ((t : ℝ) + 1))) ∧
    (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ (x : S) (t : ℝ≥0),
      c * max (nsize N x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (nsize N x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (nsize N x) κ₀)) := by
  have hQ := Trace.qn_equations N
  have hF := Trace.qn_fifo N hf
  exact ⟨Renewal.network_moment N hQ,
    Drift.drift_of_fluid_stable N hQ hF (FluidLimit.fifo_associated N hQ hF)
      (fifo_fluid_stability N.parameters hk hs)⟩
