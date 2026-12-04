-- Prove2me | solution 1 for LefebvreLemmas.nt_pow_four_add_four_pow_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:01:10.939301+00:00
-- url     : https://prove2.me/submissions/314d07eb-c810-4f62-a43c-bcdb137bd967

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 < n) : ¬ (n ^ 4 + 4 ^ n).Prime := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · intro hp
    have h2 : 2 ∣ (m + m) ^ 4 + 4 ^ (m + m) := by
      apply dvd_add
      · exact Dvd.dvd.pow ⟨m, by ring⟩ (by norm_num)
      · exact Dvd.dvd.pow ⟨2, by ring⟩ (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    have : 16 ≤ (m + m) ^ 4 := by
      have : 2 ≤ m + m := by omega
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (m + m) ^ 4 := Nat.pow_le_pow_left this 4
    have := Nat.zero_le (4 ^ (m + m))
    omega
  · have hk : 1 ≤ k := by omega
    set B := 2 ^ k with hB
    set N := 2 * k + 1 with hN
    have h4 : 4 ^ N = 4 * B ^ 4 := by
      have e1 : (4 : ℕ) ^ (2 * k + 1) = 4 * 16 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
      have e2 : ((2 : ℕ) ^ k) ^ 4 = 16 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hN, hB, e1, e2]
    have hB2 : 2 ≤ B := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hle : 2 * N * B ≤ N ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg ((N : ℤ) - B)]
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hle
    have hvB : B ^ 2 ≤ v := by nlinarith [sq_nonneg ((N : ℤ) - B)]
    have hfac : N ^ 4 + 4 ^ N = (v + 4 * N * B) * v := by
      rw [h4]
      have e1 : (N ^ 2 + 2 * B ^ 2) ^ 2 = N ^ 4 + 4 * B ^ 4 + (2 * N * B) ^ 2 := by ring
      rw [hv] at e1
      nlinarith [e1]
    rw [hfac]
    apply Nat.not_prime_mul <;> nlinarith
