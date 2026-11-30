-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_possible_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:37.069763+00:00
-- url     : https://prove2.me/submissions/05e7a307-902b-45f6-9123-113157fd3845

import Mathlib

set_option autoImplicit false

theorem solution (A W : Finset ℤ) (m : ℕ) :
    (∃ R ⊆ A, R.card = m ∧ Disjoint R W) ↔ m ≤ (A \ W).card := by
  constructor
  · rintro ⟨R, hRA, hRm, hRW⟩
    rw [← hRm]
    refine Finset.card_le_card (fun x hx => Finset.mem_sdiff.mpr ⟨hRA hx, ?_⟩)
    exact Finset.disjoint_left.mp hRW hx
  · intro h
    obtain ⟨R, hR, hRm⟩ := Finset.exists_subset_card_eq h
    refine ⟨R, hR.trans Finset.sdiff_subset, hRm, ?_⟩
    exact Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hR hx)).2)
