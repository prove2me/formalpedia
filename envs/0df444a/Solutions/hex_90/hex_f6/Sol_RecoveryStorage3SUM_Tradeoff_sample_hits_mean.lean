-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:00:36.503436+00:00
-- url     : https://prove2.me/submissions/a5c0113a-d5bb-4e1e-b243-1e0d69f05756

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card) * U.card = m * W.card * U.card.choose m := by
  have hcount : ∑ R ∈ U.powersetCard m, (R ∩ W).card =
      ∑ x ∈ W, ((U.powersetCard m).filter (fun R => x ∈ R)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Finset.sum_ite_mem, Finset.inter_comm]
  rw [hcount]
  rcases m with _ | m
  · simp
  have hx : ∀ x ∈ W, ((U.powersetCard (m + 1)).filter (fun R => x ∈ R)).card =
      (U.card - 1).choose m := by
    intro x hx
    have := Finset.card_filter_powersetCard_subset {x} U (m + 1)
      (Finset.singleton_subset_iff.mpr (hW hx)) (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton] at this
    rw [this]; simp
  rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul]
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨k, hk⟩ : ∃ k, U.card = k + 1 := ⟨U.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  have := Nat.add_one_mul_choose_eq k m
  calc W.card * k.choose m * (k + 1) = W.card * ((k + 1) * k.choose m) := by ring
    _ = W.card * ((k + 1).choose (m + 1) * (m + 1)) := by rw [this]
    _ = (m + 1) * W.card * (k + 1).choose (m + 1) := by ring
