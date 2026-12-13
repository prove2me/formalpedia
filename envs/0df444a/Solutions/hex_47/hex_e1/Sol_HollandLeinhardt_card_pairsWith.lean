-- Prove2me | solution 1 for HollandLeinhardt.card_pairsWith
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:33:45.070226+00:00
-- url     : https://prove2.me/submissions/8288fdc5-047a-4587-a32f-78966126f096

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting
import Theorems.hex_a1.hex_18.Thm_HollandLeinhardt_card_filter_inter_eq

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (k j : ℕ) :
    #(pairsWith V k j) = (Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j := by
  rw [card_filter, sum_product]
  have : ∀ K ∈ subsets V k, (∑ L ∈ subsets V k, if #(K ∩ L) = j then 1 else 0)
      = (Fintype.card V - k).choose (k - j) * k.choose j := by
    intro K hK
    rw [← card_filter, card_filter_inter_eq K (mem_powersetCard.mp hK).2, mul_comm]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_assoc]
