-- Prove2me | solution 1 for LefebvreLemmas.nt_odd_card_divisors_iff_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:00:02.973798+00:00
-- url     : https://prove2.me/submissions/9cc97c5e-7f01-47aa-849b-1738f9aa51a3

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) : Odd n.divisors.card ↔ IsSquare n := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d < n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := n.divisors.filter (fun d => ¬ d * d < n)) (fun d => d * d = n)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  set A := n.divisors.filter (fun d => d * d < n) with hA
  set B := n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) with hB
  set C := n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n) with hC
  have key : ∀ d, d ∣ n → d * (n / d) = n := fun d hd => Nat.mul_div_cancel' hd
  have hBA : B.card = A.card := by
    apply Finset.card_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [hA, hB, Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, h1, h2⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
      have := key d hdn
      have hlt : n < d * d := by omega
      nlinarith
    · intro d hd
      simp only [hA, hB, Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, h1⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_, ?_⟩ <;>
      · have := key d hdn
        nlinarith
    · intro d hd
      simp only [hB, Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro d hd
      simp only [hA, Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
  have hCc : C.card = if IsSquare n then 1 else 0 := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      rw [Finset.card_eq_one]
      refine ⟨r, ?_⟩
      ext d
      simp only [hC, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨-, -, hd⟩
        rw [hr] at hd
        exact Nat.mul_self_inj.1 hd
      · rintro rfl
        exact ⟨⟨⟨d, hr⟩, by omega⟩, by omega, hr.symm⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro d - ⟨-, hd⟩
      exact hsq ⟨d, hd.symm⟩
  have htot : n.divisors.card = 2 * A.card + C.card := by omega
  rw [htot, hCc]
  split_ifs with hsq
  · simp [hsq]
  · simp [hsq]
