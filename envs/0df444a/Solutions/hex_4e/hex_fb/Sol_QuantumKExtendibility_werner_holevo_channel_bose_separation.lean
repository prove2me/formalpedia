-- Prove2me | solution 1 for QuantumKExtendibility.werner_holevo_channel_bose_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:35:19.353042+00:00
-- url     : https://prove2.me/submissions/f105ec87-7200-4709-a76e-de855def84cf

import Mathlib.Tactic
open Nat
theorem solution (d k : Nat) (hk_lo : 2 ≤ k) (hk_hi : k ≤ d - 1) :
    0 < k - 1 ∧ (d - 1) * (k - 1) ≤ k * (d - 2) := by
  refine ⟨by omega, ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 3 := ⟨d - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
  have : b + 2 ≤ a + 2 := by simpa using hk_hi
  simp only [show a + 3 - 1 = a + 2 by omega, show a + 3 - 2 = a + 1 by omega, show b + 2 - 1 = b + 1 by omega]
  nlinarith
