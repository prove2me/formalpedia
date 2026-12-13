-- Prove2me | solution 1 for ABC.erdos_woods_one_condition_infinite
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:40:20.630499+00:00
-- url     : https://prove2.me/submissions/286538d2-96f0-401e-b110-7f7215c99fe7

import Mathlib

set_option autoImplicit false

theorem solution (a : ℕ) (ha : 2 ≤ a) :
    {d : ℕ | 1 ≤ d ∧ ∀ p : ℕ, Nat.Prime p → (p ∣ a ↔ p ∣ a + d)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => a ^ (m + 2) - a) ?_ ?_
  · intro m n hmn
    have hge : ∀ k : ℕ, a ≤ a ^ (k + 2) := by
      intro k
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : a ^ (m + 2) = a ^ (n + 2) := by
      have h := congrArg (· + a) hmn
      simpa [Nat.sub_add_cancel (hge m), Nat.sub_add_cancel (hge n)] using h
    exact Nat.succ_injective (Nat.succ_injective (Nat.pow_right_injective ha hpow))
  · intro m
    have hge2 : a ^ 2 ≤ a ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : a + 1 ≤ a ^ 2 := by nlinarith [ha]
    have hge : a ≤ a ^ (m + 2) := le_trans (by omega : a ≤ a ^ 2) hge2
    refine ⟨by omega, ?_⟩
    intro p hp
    have hsum : a + (a ^ (m + 2) - a) = a ^ (m + 2) := Nat.add_sub_of_le hge
    rw [hsum]
    exact ⟨fun h => h.trans (dvd_pow_self a (by omega)),
           fun h => hp.dvd_of_dvd_pow h⟩
