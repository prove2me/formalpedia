-- Prove2me | solution 1 for Mata2024.Bridges.realLeftContactToNNReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:48:33.812162+00:00
-- url     : https://prove2.me/submissions/7f2a8904-c228-46a6-a00f-bf03ff37ed58

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (Y : ℝ≥0→ℝ) (s : ℝ≥0) (hs : 0<s)
    (h : Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s))) :
    ContinuousWithinAt Y (Iio s) s := by
  have hc : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[<] s) (𝓝[<] (s:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact NNReal.coe_lt_coe.mpr hu
  have := h.comp hc
  refine this.congr ?_
  intro u
  simp [Function.comp]
