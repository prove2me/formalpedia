-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.count_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:16.154484+00:00
-- url     : https://prove2.me/submissions/b4e7f8e2-10f4-4aaa-9bf1-5b3508a722c4

import Mathlib
set_option autoImplicit false
theorem solution (A B A' B' : Finset ℤ) (hA : A' ⊆ A) (hB : B' ⊆ B) (c : ℤ) :
    (0 < ((A' ×ˢ B').filter (fun x => x.1 + x.2 = c)).card ↔ ∃ a ∈ A', ∃ b ∈ B', a + b = c) ∧
    ((A' ×ˢ B').filter (fun x => x.1 + x.2 = c)).card ≤
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card := by
  constructor
  · rw [Finset.card_pos]
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨x.1, hx.1.1, x.2, hx.1.2, hx.2⟩
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨(a, b), by rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, hb⟩, h⟩⟩
  · apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hA hx.1.1, hB hx.1.2⟩, hx.2⟩
