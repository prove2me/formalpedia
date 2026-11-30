-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.target_part
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:27:47.212235+00:00
-- url     : https://prove2.me/submissions/58aa3f0f-c1ff-4e22-ac9e-86c195aec5ca

import Mathlib

set_option autoImplicit false

theorem solution (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar) :
    (M.filter (fun x => x.1 + x.2 = c)).card ≤
      if c ∈ Cstar then 0 else (A.filter (fun a => c - a ∈ B)).card := by
  split_ifs with hc
  · apply le_of_eq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hsum
    exact (hM x hx).2.2 (hsum ▸ hc)
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have h := hM x hx'.1
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      refine ⟨h.1, ?_⟩
      have : c - x.1 = x.2 := by rw [← hx'.2]; ring
      rw [this]; exact h.2.1
    · intro x hx y hy hxy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      apply Prod.ext hxy
      linarith
