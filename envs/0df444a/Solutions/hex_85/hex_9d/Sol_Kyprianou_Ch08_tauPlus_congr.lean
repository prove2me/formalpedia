-- Prove2me | solution 1 for Kyprianou.Ch08.tauPlus_congr
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T15:20:28.596427+00:00
-- url     : https://prove2.me/submissions/2a747ff1-13b1-454e-9ca6-08ec695ab8c1

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ∀ {Ω : Type*} {X X' : ℝ≥0 → Ω → ℝ} {a : ℝ} {ω : Ω}
    (h : ∀ u, X u ω = X' u ω),
    Kyprianou.Ch08.tauPlus X a ω = Kyprianou.Ch08.tauPlus X' a ω := by
  intro Ω X X' a ω h
  have hs : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ a < X u ω}
      = {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ a < X' u ω} := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨u, hu0, hut, ha⟩
      refine ⟨u, hu0, hut, ?_⟩
      rw [← h u]
      exact ha
    · rintro ⟨u, hu0, hut, ha⟩
      refine ⟨u, hu0, hut, ?_⟩
      rw [h u]
      exact ha
  unfold Kyprianou.Ch08.tauPlus
  rw [hs]
