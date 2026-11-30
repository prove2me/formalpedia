-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.case34_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:50.45314+00:00
-- url     : https://prove2.me/submissions/a97e83b0-6e54-44b4-8179-ab76f95c29de

import Mathlib
set_option autoImplicit false
theorem solution (A B : Finset ℤ) (P : Finset (ℤ × ℤ)) (hP : P ⊆ A ×ˢ B) :
    ((P ×ˢ P).filter (fun x => x.1.1 = x.2.1)).card ≤ A.card * B.card ^ 2 ∧
      ((P ×ˢ P).filter (fun x => x.1.1 ≠ x.2.1)).card ≤ (A.card * B.card) ^ 2 := by
  constructor
  · have hinj : Set.InjOn (fun x : (ℤ × ℤ) × (ℤ × ℤ) => (x.1.1, x.1.2, x.2.2))
        ((P ×ˢ P).filter (fun x => x.1.1 = x.2.1) : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
      rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hx ⟨⟨c, d⟩, ⟨c', d'⟩⟩ hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [Prod.mk.injEq] at hxy ⊢
      obtain ⟨h1, h2, h3⟩ := hxy
      exact ⟨⟨h1, h2⟩, by rw [← hx.2, ← hy.2, h1], h3⟩
    have hmaps : ∀ x ∈ (P ×ˢ P).filter (fun x => x.1.1 = x.2.1),
        (fun x : (ℤ × ℤ) × (ℤ × ℤ) => (x.1.1, x.1.2, x.2.2)) x ∈ A ×ˢ (B ×ˢ B) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_product] at hx
      have h1 := Finset.mem_product.mp (hP hx.1.1)
      have h2 := Finset.mem_product.mp (hP hx.1.2)
      simp only [Finset.mem_product]
      exact ⟨h1.1, h1.2, h2.2⟩
    calc _ ≤ (A ×ˢ (B ×ˢ B)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = A.card * B.card ^ 2 := by rw [Finset.card_product, Finset.card_product, sq]
  · calc _ ≤ (P ×ˢ P).card := Finset.card_filter_le _ _
      _ = P.card ^ 2 := by rw [Finset.card_product, sq]
      _ ≤ (A.card * B.card) ^ 2 := by
        apply Nat.pow_le_pow_left
        calc P.card ≤ (A ×ˢ B).card := Finset.card_le_card hP
          _ = A.card * B.card := Finset.card_product A B
