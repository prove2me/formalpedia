-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_dist_lt_of_dist_lt_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:10:04.981707+00:00
-- url     : https://prove2.me/submissions/00cc6197-5b41-4489-84a6-390a9579828e

import Mathlib
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas



namespace FiniteEnergyPlane

/-- Points near the graph of a continuous function on a compact set. Let `f` be continuous on a
compact set `K`. For every `ε > 0` there is `δ > 0` such that, whenever `a, a' ∈ K` satisfy
`dist a a' < δ` and `y` satisfies `dist y (f a') < δ`, then `dist y (f a) < ε`. -/
theorem exists_pos_dist_lt_of_dist_lt_of_isCompact_aux {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ a' ∈ K, ∀ y : Y, dist a a' < δ → dist y (f a') < δ →
      dist y (f a) < ε := by
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε), fun a ha a' ha' y h1 h2 => ?_⟩
  have h3 := hδ₀' a ha a' ha' (h1.trans_le (min_le_left _ _))
  have h4 := h2.trans_le (min_le_right _ _)
  calc dist y (f a) ≤ dist y (f a') + dist (f a') (f a) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm (f a')]; exact add_lt_add h4 h3
    _ = ε := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ a' ∈ K, ∀ y : Y, dist a a' < δ → dist y (f a') < δ →
      dist y (f a) < ε :=
  exists_pos_dist_lt_of_dist_lt_of_isCompact_aux hK hf hε
