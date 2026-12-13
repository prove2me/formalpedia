-- Prove2me | solution 1 for ABC.erdos_woods_two_conditions_gap_radical
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:41:14.197981+00:00
-- url     : https://prove2.me/submissions/9d4c1473-e7ec-4e19-970d-d684b33748e9

import Mathlib

set_option autoImplicit false

theorem solution (a d : ℕ) (hd : 1 ≤ d)
    (h : ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))) :
    (∏ p ∈ (a * (a + 1)).primeFactors, p) ∣ d := by
  rw [← Nat.radical_eq_prod_primeFactors]
  refine (Nat.radical_dvd_iff (by omega : d ≠ 0)).2 ?_
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  obtain ⟨hpp, hpdvd, -⟩ := hp
  refine ⟨hpp, ?_, by omega⟩
  have h0 : p ∣ a ↔ p ∣ a + d := by
    have := h ⟨0, by norm_num⟩ p hpp
    simpa using this
  have h1 : p ∣ a + 1 ↔ p ∣ a + d + 1 := by
    have := h ⟨1, by norm_num⟩ p hpp
    simpa using this
  rcases hpp.dvd_mul.mp hpdvd with hpa | hpa
  · simpa using Nat.dvd_sub (h0.1 hpa) hpa
  · simpa using Nat.dvd_sub (h1.1 hpa) hpa
