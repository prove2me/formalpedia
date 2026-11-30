-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_law_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:24:00.536139+00:00
-- url     : https://prove2.me/submissions/1a827b9c-89f5-472c-a4ce-0af4e4a9183a

import Theorems.hex_1c.hex_e5.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_law

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), W.card.choose j * (U.card - W.card).choose (m - j) =
      U.card.choose m := by
  rw [← Finset.card_powersetCard m U]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun R => (R ∩ W).card) (t := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [sample_hits_law U W hW m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · intro R hR
    have h1 : (R ∩ W).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hR
    rw [Finset.mem_coe, Finset.mem_range]
    show (R ∩ W).card < m + 1
    omega
