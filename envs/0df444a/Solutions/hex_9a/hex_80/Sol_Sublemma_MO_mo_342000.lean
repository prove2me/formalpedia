-- Prove2me | solution 1 for Sublemma.MO.mo_342000
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:21.371692+00:00
-- url     : https://prove2.me/submissions/3469cc05-bfc5-46ff-9f5e-d4c3601edc5c

import Mathlib

set_option autoImplicit false

/-- Trial division up to 99 proves primality below 10000. -/
theorem OMA.prime_of_342000 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 10000)
    (h : ∀ m ∈ Finset.Icc 2 99, m * m ≤ p → ¬ m ∣ p) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm99 : m ≤ 99 := by
    by_contra hc
    have h100 : 100 ≤ m := by omega
    have hsq : 100 * 100 ≤ m * m := Nat.mul_le_mul h100 h100
    omega
  exact h m (Finset.mem_Icc.2 ⟨hm2, hm99⟩) hmm

theorem OMA.aux1_342000 : ∀ n ∈ Finset.range 100, 3 ≤ n → n % 2 = 1 →
    ∃ a ∈ Finset.Icc 1 13, 0 < n - a ∧ 2 ≤ a ^ 2 + (n - a) ^ 2 ∧
      ∀ m ∈ Finset.Icc 2 99, m * m ≤ a ^ 2 + (n - a) ^ 2 → ¬ m ∣ a ^ 2 + (n - a) ^ 2 := by
  decide +kernel

theorem OMA.aux2_342000 : ∀ a ∈ Finset.Icc 1 50, ∃ b ∈ Finset.Icc 1 13, 2 ≤ a ^ 2 + b ^ 2 ∧
    ∀ m ∈ Finset.Icc 2 99, m * m ≤ a ^ 2 + b ^ 2 → ¬ m ∣ a ^ 2 + b ^ 2 := by
  decide +kernel

theorem solution :
    (∀ n : ℕ, 3 ≤ n → n < 100 → Odd n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ (a ^ 2 + b ^ 2).Prime) ∧
    (∀ a : ℕ, 0 < a → a ≤ 50 → ∃ b : ℕ, 0 < b ∧ (a ^ 2 + b ^ 2).Prime) := by
  constructor
  · intro n h3 hlt hodd
    obtain ⟨a, ha, h2, h4, h5⟩ :=
      OMA.aux1_342000 n (Finset.mem_range.2 hlt) h3 (Nat.odd_iff.mp hodd)
    obtain ⟨ha1, ha13⟩ := Finset.mem_Icc.1 ha
    have hb : n - a ≤ 98 := by omega
    have e1 : a ^ 2 ≤ 169 := by nlinarith
    have e2 : (n - a) ^ 2 ≤ 9604 := by nlinarith
    exact ⟨a, n - a, ha1, h2, by omega, OMA.prime_of_342000 _ h4 (by omega) h5⟩
  · intro a h0 h50
    obtain ⟨b, hb, h4, h5⟩ := OMA.aux2_342000 a (Finset.mem_Icc.2 ⟨h0, h50⟩)
    obtain ⟨hb1, hb13⟩ := Finset.mem_Icc.1 hb
    have e1 : a ^ 2 ≤ 2500 := by nlinarith
    have e2 : b ^ 2 ≤ 169 := by nlinarith
    exact ⟨b, hb1, OMA.prime_of_342000 _ h4 (by omega) h5⟩
