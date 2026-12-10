-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.stepB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:14:17.430333+00:00
-- url     : https://prove2.me/submissions/13ebf5d9-99de-405d-9875-12f6d3a97a05

import Mathlib
set_option autoImplicit false

theorem solution {P e : ℕ} (hP : 0 < P) (h : e % P + 1 = P) : (e + 1) % P = 0 ∧ (e + 1) / P = e / P + 1 := by
  have h1 := Nat.div_add_mod e P
  have h2 : e + 1 = P * (e / P + 1) := by rw [mul_add, mul_one]; omega
  rw [h2]
  exact ⟨Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ hP⟩
