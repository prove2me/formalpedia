-- Prove2me | solution 1 for Noba2021.Bridges.passageLeftSequenceCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:09.572169+00:00
-- url     : https://prove2.me/submissions/edb5524b-0890-4db5-8085-06cc1ecb3b95

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (T : ℝ → ℝ≥0∞) (hT : Monotone T) (a : ℝ) (b : ℕ → ℝ)
    (hb : ∀ n, b n < a) (hc : Tendsto b atTop (𝓝 a))
    (h : (⨆ n, T (b n)) = T a) : Tendsto T (𝓝[<]a) (𝓝 (T a)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    rw [← h] at hl
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp hl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hb n))] with x hx
    exact hn.trans_le (hT hx.le)
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hT hx.le).trans_lt hu
