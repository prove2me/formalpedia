-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_even_nullity2_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:16:01.75913+00:00
-- url     : https://prove2.me/submissions/223c58df-e06c-41da-92df-2aad1808c135


theorem solution (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a ≥ 2 ∧ (a - 2) * s = 2 * (a - 1)) ↔ ((a = 3 ∧ s = 4) ∨ (a = 4 ∧ s = 3)) := by
  constructor
  · rintro ⟨ha2, h⟩
    match s, hs, h with
    | 2, _, h => omega
    | 3, _, h => omega
    | 4, _, h => omega
    | s+5, _, h =>
      have h1 : (a - 2) * 5 ≤ (a - 2) * (s + 5) := Nat.mul_le_mul_left _ (by omega)
      rw [h] at h1
      have h2 : a - 2 = 0 := by omega
      rw [h2, Nat.zero_mul] at h
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
#print axioms solution
