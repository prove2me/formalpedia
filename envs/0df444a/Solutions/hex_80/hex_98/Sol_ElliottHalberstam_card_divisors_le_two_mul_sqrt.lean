-- Prove2me | solution 1 for ElliottHalberstam.card_divisors_le_two_mul_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.198846+00:00
-- url     : https://prove2.me/submissions/7f2d80c9-159e-4610-8b39-2a84808e470c

import Mathlib

open Finset
theorem solution (n : ℕ) : #n.divisors ≤ 2 * Nat.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set s := Nat.sqrt n with hs
  have hsplit : n.divisors = {d ∈ n.divisors | d ≤ s} ∪ {d ∈ n.divisors | ¬ d ≤ s} :=
    (filter_union_filter_not_eq _ _).symm
  have hA : #{d ∈ n.divisors | d ≤ s} ≤ s := by
    have : {d ∈ n.divisors | d ≤ s} ⊆ Icc 1 s := fun d hd ↦ by
      rw [mem_filter, Nat.mem_divisors] at hd
      exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩
    simpa using card_le_card this
  have hB : #{d ∈ n.divisors | ¬ d ≤ s} ≤ s := by
    have hmaps : ∀ d ∈ {d ∈ n.divisors | ¬ d ≤ s}, n / d ∈ Icc 1 s := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hds⟩ := hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      refine mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos, ?_⟩
      have h1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
      have h2 : n / d < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul hdpos]
        calc n < (s + 1) * (s + 1) := h1
          _ ≤ (s + 1) * d := Nat.mul_le_mul_left _ (by omega)
      omega
    have hinj : Set.InjOn (fun d ↦ n / d) ({d ∈ n.divisors | ¬ d ≤ s} : Finset ℕ) := by
      intro d hd d' hd' h
      simp only [coe_filter, Nat.mem_divisors] at hd hd'
      have e1 := Nat.div_div_self hd.1.1 hn.ne'
      have e2 := Nat.div_div_self hd'.1.1 hn.ne'
      simp only at h
      rw [← e1, ← e2, h]
    simpa using card_le_card_of_injOn _ hmaps hinj
  calc #n.divisors ≤ #{d ∈ n.divisors | d ≤ s} + #{d ∈ n.divisors | ¬ d ≤ s} := by
        conv_lhs => rw [hsplit]
        exact card_union_le _ _
    _ ≤ 2 * s := by omega
