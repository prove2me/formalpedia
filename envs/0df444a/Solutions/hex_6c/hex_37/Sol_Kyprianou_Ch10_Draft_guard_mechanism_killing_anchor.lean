-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mechanism_killing_anchor
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:58:41.864072+00:00
-- url     : https://prove2.me/submissions/606afb5a-d4b2-4c62-9c84-05c54f420d81

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = 0 ↔ T.killing = 0 := by
  intro T
  have h0 : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    have hz : (fun z : ℝ≥0 => Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z) = (0 : ℝ≥0 → ℝ) := by
      funext z
      simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand]
      split <;> simp
    have hI : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
      rw [hz]
      simp
    simp [Kyprianou.Ch10.Mechanism.psi, hI]
  constructor
  · intro h
    rw [h0] at h
    simpa using h
  · intro h
    rw [h0]
    simp [h]
