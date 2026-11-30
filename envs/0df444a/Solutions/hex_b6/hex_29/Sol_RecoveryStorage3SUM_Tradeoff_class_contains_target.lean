-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_contains_target
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:55:28.708784+00:00
-- url     : https://prove2.me/submissions/8ae03dc1-df6f-4200-b861-b38789ec471c

import Mathlib

set_option autoImplicit false

theorem solution (A B Cs : Finset ℤ) (p c : ℤ) (hc : c ∉ Cs) :
    (A ×ˢ B).filter (fun x => x.1 + x.2 = c) ⊆
        (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 ∉ Cs) ∧
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card ≤
        ((A ×ˢ B).filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 ∉ Cs)).card := by
  have hsub : (A ×ˢ B).filter (fun x => x.1 + x.2 = c) ⊆
      (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 ∉ Cs) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by rw [hx.2], by rw [hx.2]; exact hc⟩
  exact ⟨hsub, Finset.card_le_card hsub⟩
