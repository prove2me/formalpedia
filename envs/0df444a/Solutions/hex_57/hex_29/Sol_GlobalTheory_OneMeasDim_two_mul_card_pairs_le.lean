-- Prove2me | solution 1 for GlobalTheory.OneMeasDim.two_mul_card_pairs_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T13:25:13.887514+00:00
-- url     : https://prove2.me/submissions/18eb57df-19d3-4b49-8c7f-c0d2ffb21c85

import Mathlib
theorem solution (p : ℕ) :
    2 * ∑ i : Fin p, (Finset.univ.filter (fun j : Fin p => i < j)).card ≤ p ^ 2 := by
  have h : ∀ i : Fin p, (Finset.univ.filter (fun j : Fin p => i < j)).card ≤ p - 1 - i := by
    intro i
    have : Finset.univ.filter (fun j : Fin p => i < j) = Finset.Ioi i := by ext; simp
    rw [this, Fin.card_Ioi]
  have h2 : ∑ i : Fin p, (Finset.univ.filter (fun j : Fin p => i < j)).card ≤ ∑ i : Fin p, (p - 1 - (i:ℕ)) := Finset.sum_le_sum (fun i _ => h i)
  have h3 : ∑ i : Fin p, (p - 1 - (i:ℕ)) = ∑ i ∈ Finset.range p, (p - 1 - i) := Fin.sum_univ_eq_sum_range (fun i => p - 1 - i) p
  have h4 : ∑ i ∈ Finset.range p, (p - 1 - i) = ∑ i ∈ Finset.range p, i := Finset.sum_range_reflect (fun i => i) p
  have h5 := Finset.sum_range_id_mul_two p
  have h6 : p * (p - 1) ≤ p ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega
