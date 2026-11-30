-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_2_choice_of_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:26.275128+00:00
-- url     : https://prove2.me/submissions/280ec816-3ab0-462d-8184-1d81640f8705

import Mathlib

theorem solution (c a : ℕ) : ∃ C e : ℕ, ∀ n t : ℕ,
    100 * (c * (C * (n + t + 1) ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) + 1) ^ (2 * t) <
      2 ^ (C * (n + t + 1) ^ e) := by
  set e := a + 2 with he
  set Q := 7 + 2 * (2 * c + a + a * e + 1) with hQ
  set M := 4 * a + Q with hM
  set m := M + M with hm
  refine ⟨2 ^ m, e, fun n t => ?_⟩
  set N := n + t + 1 with hN
  have hN1 : 1 ≤ N := by omega
  -- 2^m > 7 + 2*(2c + a(m+1) + a e + 1) =: K + 7
  have hMlt : M < 2 ^ M := Nat.lt_two_pow_self
  have hbig : 7 + 2 * (2 * c + a * (m + 1) + a * e + 1) < 2 ^ m := by
    have h2m : 2 ^ m = 2 ^ M * 2 ^ M := by rw [hm, pow_add]
    rw [h2m]
    have : (M + 1) * (M + 1) ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hMlt hMlt
    nlinarith
  -- auxiliary bounds
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hNe : N ^ e ≤ 2 ^ (e * N) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le e
  have hk1 : 2 ^ m * N ^ e + 1 ≤ 2 ^ (m + 1 + e * N) := by
    have : 1 ≤ N ^ e := Nat.one_le_pow _ _ hN1
    calc 2 ^ m * N ^ e + 1 ≤ 2 ^ m * N ^ e + 2 ^ m * N ^ e := by
          have : 1 ≤ 2 ^ m * N ^ e := Nat.one_le_iff_ne_zero.mpr (by positivity)
          omega
      _ = 2 ^ (m + 1) * N ^ e := by rw [pow_succ]; ring
      _ ≤ 2 ^ (m + 1) * 2 ^ (e * N) := Nat.mul_le_mul_left _ hNe
      _ = 2 ^ (m + 1 + e * N) := by rw [← pow_add]
  have hka : (2 ^ m * N ^ e + 1) ^ a ≤ 2 ^ (a * (m + 1 + e * N)) := by
    rw [mul_comm a, pow_mul]; exact Nat.pow_le_pow_left hk1 a
  have hna : c * (n + 1) ^ a ≤ c * N ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a)
  set E1 := c + a * (m + 1 + e * N) + c * N ^ a + 1 with hE1
  have hA : c * (2 ^ m * N ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) + 1 ≤ 2 ^ E1 := by
    have h1 : c * (2 ^ m * N ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) ≤
        2 ^ c * 2 ^ (a * (m + 1 + e * N)) * 2 ^ (c * N ^ a) :=
      Nat.mul_le_mul (Nat.mul_le_mul hc hka) (Nat.pow_le_pow_right (by norm_num) hna)
    have h2 : 2 ^ c * 2 ^ (a * (m + 1 + e * N)) * 2 ^ (c * N ^ a) =
        2 ^ (c + a * (m + 1 + e * N) + c * N ^ a) := by rw [pow_add, pow_add]
    have h3 : 1 ≤ 2 ^ (c + a * (m + 1 + e * N) + c * N ^ a) := Nat.one_le_two_pow
    have hX := h1.trans h2.le
    rw [hE1, pow_succ (2 : ℕ) (c + a * (m + 1 + e * N) + c * N ^ a)]; omega
  have hAp : (c * (2 ^ m * N ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) + 1) ^ (2 * t) ≤
      2 ^ (E1 * (2 * t)) := by
    have := Nat.pow_le_pow_left hA (2 * t); rwa [← pow_mul] at this
  -- exponent bound: 7 + E1*(2t) < 2^m * N^e
  have hNpow : ∀ j ≤ e, N ^ j ≤ N ^ e := fun j hj => Nat.pow_le_pow_right hN1 hj
  have hexp : 7 + E1 * (2 * t) < 2 ^ m * N ^ e := by
    have ht : t ≤ N := by omega
    have hNe1 : 1 ≤ N ^ e := Nat.one_le_pow _ _ hN1
    have b1 : N ≤ N ^ e := by have := hNpow 1 (by omega); simpa using this
    have b2 : N * N ≤ N ^ e := by have := hNpow 2 (by omega); simpa [pow_two] using this
    have b3 : N * N ^ a ≤ N ^ e := by
      have := hNpow (a + 1) (by omega); rwa [pow_succ, mul_comm] at this
    set K' := 2 * c + a * (m + 1) + a * e + 1 with hK'
    have hE1N : E1 * N = c * N + a * (m + 1) * N + a * e * (N * N) + c * (N * N ^ a) + N := by
      rw [hE1]; ring
    have i1 : c * N ≤ c * N ^ e := Nat.mul_le_mul_left _ b1
    have i2 : a * (m + 1) * N ≤ a * (m + 1) * N ^ e := Nat.mul_le_mul_left _ b1
    have i3 : a * e * (N * N) ≤ a * e * N ^ e := Nat.mul_le_mul_left _ b2
    have i4 : c * (N * N ^ a) ≤ c * N ^ e := Nat.mul_le_mul_left _ b3
    have hEN : E1 * N ≤ K' * N ^ e := by
      rw [hE1N]
      calc _ ≤ c * N ^ e + a * (m + 1) * N ^ e + a * e * N ^ e + c * N ^ e + N ^ e :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add i1 i2) i3) i4) b1
        _ = K' * N ^ e := by rw [hK']; ring
    have h2t : E1 * (2 * t) ≤ 2 * (E1 * N) := by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    have h' : (7 + 2 * K') * N ^ e < 2 ^ m * N ^ e :=
      Nat.mul_lt_mul_of_pos_right hbig (by omega)
    have hexpand : (7 + 2 * K') * N ^ e = 7 * N ^ e + 2 * (K' * N ^ e) := by ring
    omega
  calc 100 * (c * (2 ^ m * N ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) + 1) ^ (2 * t)
      ≤ 2 ^ 7 * 2 ^ (E1 * (2 * t)) := Nat.mul_le_mul (by norm_num) hAp
    _ = 2 ^ (7 + E1 * (2 * t)) := by rw [pow_add]
    _ < 2 ^ (2 ^ m * N ^ e) := Nat.pow_lt_pow_right (by norm_num) hexp
