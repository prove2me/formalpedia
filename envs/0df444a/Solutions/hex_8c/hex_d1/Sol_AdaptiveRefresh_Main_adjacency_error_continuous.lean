-- Prove2me | solution 1 for AdaptiveRefresh.Main.adjacency_error_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T23:17:17.539508+00:00
-- url     : https://prove2.me/submissions/153368e9-b6e4-4dcd-ac7a-9c4800c4a190

import Theorems.hex_ac.hex_48.Thm_AdaptiveRefresh_Main_adjacency_and_termination_continuous

open MeasureTheory AdaptiveRefresh.Main

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω | ∀ i : ℕ,
      opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤ η * initialMaxDegree n G / 2} :=
  (adjacency_and_termination_continuous n G η t hctx S hS).trans
    (measure_mono fun _ hω => hω.2)
