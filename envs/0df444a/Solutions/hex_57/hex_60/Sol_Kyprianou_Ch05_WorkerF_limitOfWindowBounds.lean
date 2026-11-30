-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.limitOfWindowBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:34.842195+00:00
-- url     : https://prove2.me/submissions/2a06da16-6e04-4a43-84f6-e0b930f8d0e9

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Use the order characterization of convergence and choose one window for each strict upper or lower bound. -/
theorem solution {ι : Type} (l : Filter ι) [NeBot l]
    (q : ℝ → ℝ) (lo hi : ι → ℝ) (L R : ι → ℝ → ℝ) (a : ℝ)
    (hlo : Tendsto lo l (nhds a)) (hhi : Tendsto hi l (nhds a))
    (hL : ∀ i, Tendsto (L i) atTop (nhds (lo i)))
    (hR : ∀ i, Tendsto (R i) atTop (nhds (hi i)))
    (hBound : ∀ i, ∀ᶠ x in atTop, L i x ≤ q x ∧ q x ≤ R i x) :
    Tendsto q atTop (nhds a) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi'⟩ := ((tendsto_order.1 hlo).1 b hb).exists
    filter_upwards [((tendsto_order.1 (hL i)).1 b hi'), hBound i] with x hx h
    exact lt_of_lt_of_le hx h.1
  · intro b hb
    obtain ⟨i, hi'⟩ := ((tendsto_order.1 hhi).2 b hb).exists
    filter_upwards [((tendsto_order.1 (hR i)).2 b hi'), hBound i] with x hx h
    exact lt_of_le_of_lt h.2 hx

