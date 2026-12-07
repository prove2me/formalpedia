-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mechanism_psi_jumpfree_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:00.487951+00:00
-- url     : https://prove2.me/submissions/ddffd9ee-e1e1-400d-8070-f124f9fc7f89


import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (q : ℝ≥0) (d : ℝ) (v : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) theta
        = -(q : ℝ) - d * (theta : ℝ) + (v : ℝ) * (theta : ℝ) ^ (2 : ℕ) / 2 := by
  intro q d v theta
  have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ∂
      (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v).jumps) = 0 := by
    simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
  simp only [Kyprianou.Ch10.Mechanism.psi]
  rw [hj]
  simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
