-- Prove2me | solution 1 for MixedPB.rebalancing_preserves_payment_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:25:04.587868+00:00
-- url     : https://prove2.me/submissions/867b6c70-93fd-4f4f-8543-cedd8aeac8db

import Theorems.hex_bc.hex_81.Thm_MixedPB_rebalanced_profile_is_water_filling

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π b : Fin n → ℝ)
    (hb : IsRebalanced I α π b) (i j : Fin n) (hij : π i ≤ π j) :
    b j ≤ b i ∧ π i + b i ≤ π j + b j := by
  obtain ⟨L, hL, -⟩ := rebalanced_profile_is_water_filling I α hα π b hb
  rw [hL i, hL j]
  refine ⟨max_le_max le_rfl (by linarith), ?_⟩
  rcases le_total (L - π i) 0 with h | h
  · rw [max_eq_left h]
    have := le_max_left 0 (L - π j); linarith
  · rw [max_eq_right h]
    have := le_max_right 0 (L - π j); linarith
