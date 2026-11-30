-- Prove2me | solution 1 for CountingLinExt33.binomial_chain
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:08:20.97218+00:00
-- url     : https://prove2.me/submissions/df518fa0-0ceb-47db-ba54-478422d1dc5d

import Mathlib

theorem solution (n b r s : ℕ) (hn : b + r ≤ n) (hs : 2 * s ≤ r) :
    Nat.choose (b + 2 * s + 1) (2 * s + 1) ≤ Nat.choose (b + r + 1) (r + 1) ∧
    (r + 1) * Nat.choose (b + r + 1) (r + 1) = (b + r + 1) * Nat.choose (b + r) r ∧
    Nat.choose (b + r + 1) (r + 1) ≤ (n + 1) * Nat.choose (b + r) r := by
  have hpart2 : (r + 1) * Nat.choose (b + r + 1) (r + 1) = (b + r + 1) * Nat.choose (b + r) r := by
    linarith [Nat.add_one_mul_choose_eq (b + r) r]
  refine ⟨?_, hpart2, ?_⟩
  · rw [Nat.add_assoc b (2 * s) 1, Nat.add_assoc b r 1,
      ← @Nat.choose_symm_add b (2 * s + 1), ← @Nat.choose_symm_add b (r + 1)]
    exact Nat.choose_le_choose b (by omega)
  · calc Nat.choose (b + r + 1) (r + 1)
        ≤ (r + 1) * Nat.choose (b + r + 1) (r + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
      _ = (b + r + 1) * Nat.choose (b + r) r := hpart2
      _ ≤ (n + 1) * Nat.choose (b + r) r := Nat.mul_le_mul_right _ (by omega)
