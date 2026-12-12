-- Prove2me | solution 2 for LefebvreLemmas.nt_infinite_dvd_two_pow_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T00:56:00.736754+00:00
-- url     : https://prove2.me/submissions/a8bfecdd-15a7-430c-8363-08fe8655c49b

import Mathlib

set_option autoImplicit false

private lemma three_pow_dvd (n : ℕ) : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
  have key : ∀ n : ℕ, (3 : ℤ) ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have e : (2 : ℤ) ^ (3 ^ (k + 1)) + 1 =
          (2 ^ 3 ^ k + 1) * ((2 ^ 3 ^ k + 1) ^ 2 - 3 * 2 ^ 3 ^ k) := by
        rw [pow_succ, pow_mul]; ring
      rw [e, pow_succ]
      apply mul_dvd_mul ih
      have h3 : (3 : ℤ) ∣ 2 ^ 3 ^ k + 1 := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans ih
      exact dvd_sub (dvd_pow h3 two_ne_zero) (dvd_mul_right 3 _)
  exact_mod_cast key n

theorem solution : Set.Infinite {n : ℕ | n ∣ 2 ^ n + 1} := by
  have hsub : Set.range (fun k : ℕ => 3 ^ k) ⊆ {n : ℕ | n ∣ 2 ^ n + 1} := by
    rintro _ ⟨k, rfl⟩
    exact (pow_dvd_pow 3 (Nat.le_succ k)).trans (three_pow_dvd k)
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
  intro a b hab
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hab
