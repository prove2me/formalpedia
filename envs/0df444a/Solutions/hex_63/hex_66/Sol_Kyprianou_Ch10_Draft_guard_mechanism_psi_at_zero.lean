-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mechanism_psi_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:01.796868+00:00
-- url     : https://prove2.me/submissions/c3646cdf-83e0-4052-a643-e519fdf62f4c

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) ∧
        (Kyprianou.Ch10.Mechanism.psi T 0 = 0 ↔ T.killing = 0) := by
  intro T
  have hz : (fun z : ℝ≥0 => Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z) = (0 : ℝ≥0 → ℝ) := by
    funext z
    simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand]
    split <;> simp
  have hI : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
    rw [hz]
    simp
  have hpsi : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Kyprianou.Ch10.Mechanism.psi, hI]
  refine ⟨hpsi, ?_⟩
  constructor
  · intro h
    rw [hpsi] at h
    simpa using h
  · intro h
    rw [hpsi]
    simp [h]
