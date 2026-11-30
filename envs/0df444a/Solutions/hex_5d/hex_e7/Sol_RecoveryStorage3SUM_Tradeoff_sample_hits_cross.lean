-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_cross
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:42:06.14913+00:00
-- url     : https://prove2.me/submissions/54ec79c8-0601-4529-91db-65370d7932e2

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (U W W' : Finset α) (hW : W ⊆ U) (hW' : W' ⊆ U)
    (hd : Disjoint W W') (m : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card * (R ∩ W').card) * (U.card * (U.card - 1)) =
      m * (m - 1) * (W.card * W'.card) * U.card.choose m := by
  have hterm : ∀ R : Finset α, (R ∩ W).card * (R ∩ W').card =
      ((W ×ˢ W').filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)).card := by
    intro R
    have : (W ×ˢ W').filter (fun p => p.1 ∈ R ∧ p.2 ∈ R) = (R ∩ W) ×ˢ (R ∩ W') := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
    rw [this, Finset.card_product]
  have hcount : ∑ R ∈ U.powersetCard m, (R ∩ W).card * (R ∩ W').card =
      ∑ p ∈ W ×ˢ W', ((U.powersetCard m).filter (fun R => p.1 ∈ R ∧ p.2 ∈ R)).card := by
    simp_rw [hterm, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hcount]
  rcases (show m < 2 ∨ ∃ k, m = k + 2 from by
    rcases m with _ | _ | k
    · left; omega
    · left; omega
    · right; exact ⟨k, rfl⟩) with hm | ⟨k, rfl⟩
  · have h0 : ∀ p ∈ W ×ˢ W',
        ((U.powersetCard m).filter (fun R => p.1 ∈ R ∧ p.2 ∈ R)).card = 0 := by
      intro p hp
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro R hR ⟨h1, h2⟩
      have hR' := (Finset.mem_powersetCard.mp hR).2
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hd
        (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)
      have : ({p.1, p.2} : Finset α).card ≤ R.card :=
        Finset.card_le_card (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
      rw [Finset.card_pair hne] at this; omega
    rw [Finset.sum_eq_zero h0]
    interval_cases m <;> simp
  have hp : ∀ p ∈ W ×ˢ W',
      ((U.powersetCard (k + 2)).filter (fun R => p.1 ∈ R ∧ p.2 ∈ R)).card =
        (U.card - 2).choose k := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hd h1 (h ▸ h2)
    have hsub : ({p.1, p.2} : Finset α) ⊆ U := by
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · exact hW h1
      · exact hW' h2
    have hc := Finset.card_pair hne
    have := Finset.card_filter_powersetCard_subset {p.1, p.2} U (k + 2) hsub (by omega)
    rw [hc] at this
    rw [show ((U.powersetCard (k + 2)).filter (fun R => p.1 ∈ R ∧ p.2 ∈ R)) =
        (U.powersetCard (k + 2)).filter (fun R => {p.1, p.2} ⊆ R) by
      ext R; simp [Finset.insert_subset_iff], this]
    simp
  rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul, Finset.card_product]
  rcases (show U.card < 2 ∨ ∃ j, U.card = j + 2 from by
    rcases U.card with _ | _ | j
    · left; omega
    · left; omega
    · right; exact ⟨j, rfl⟩) with hU | ⟨j, hj⟩
  · have : U.card.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; interval_cases (U.card) <;> simp
  rw [hj, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega,
    show k + 2 - 1 = k + 1 by omega]
  have e1 := Nat.add_one_mul_choose_eq j k
  have e2 := Nat.add_one_mul_choose_eq (j + 1) (k + 1)
  calc W.card * W'.card * j.choose k * ((j + 2) * (j + 1))
      = W.card * W'.card * ((j + 1 + 1) * ((j + 1) * j.choose k)) := by ring
    _ = W.card * W'.card * ((j + 1 + 1) * ((j + 1).choose (k + 1)) * (k + 1)) := by
        rw [e1]; ring
    _ = W.card * W'.card * ((j + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) * (k + 1)) := by
        rw [e2]
    _ = (k + 2) * (k + 1) * (W.card * W'.card) * (j + 2).choose (k + 2) := by ring
