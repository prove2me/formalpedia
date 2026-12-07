-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_cumulant_ode_initial_identity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:00.547198+00:00
-- url     : https://prove2.me/submissions/8deeff75-e08b-4270-8502-7431ab464121


import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (u : ℝ → ℝ≥0 → ℝ) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.HasCumulantODE u T →
        (∀ theta : ℝ≥0, u 0 theta = (theta : ℝ)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ theta : ℝ≥0, 0 ≤ u t theta) := by
  intro u T h
  exact ⟨h.1, fun t ht theta => (h.2 t ht theta).1⟩
