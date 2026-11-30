-- Prove2me | solution 1 for PvsNP.expanded_block_rank
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T05:45:28.955835+00:00
-- url     : https://prove2.me/submissions/40fbb398-6f97-4a99-9977-e6dc9778cb7e

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

set_option autoImplicit false

/-- Expansion of the whole blocks in each window survives deletion of
diagnostic labels, with one unit of loss per deleted label. -/
theorem solution {Slot Block Label : Type} [DecidableEq Label]
    (slots : Finset Slot) (blocks : Finset Block) (whole : Slot → Finset Block)
    (neighbors : Block → Finset Label) (available excluded : Slot → Finset Label)
    (k rate split budget : ℕ)
    (covered : blocks.card ≤ split + ∑ i ∈ slots, (whole i).card)
    (localSize : ∀ i ∈ slots, (whole i).card ≤ k)
    (expands : ∀ set : Finset Block, set.card ≤ k →
      rate * set.card ≤ (set.biUnion neighbors).card)
    (owned : ∀ i ∈ slots, (whole i).biUnion neighbors ⊆ available i)
    (deletion : (∑ i ∈ slots, (excluded i).card) ≤ budget) :
    rate * blocks.card ≤ rate * split +
      (∑ i ∈ slots, (available i \ excluded i).card) + budget := by
  have perSlot (i : Slot) (hi : i ∈ slots) :
      rate * (whole i).card ≤ (available i \ excluded i).card + (excluded i).card :=
    le_trans (expands (whole i) (localSize i hi))
      (le_trans (Finset.card_le_card (owned i hi)) Finset.card_le_card_sdiff_add_card)
  calc
    rate * blocks.card ≤ rate * (split + ∑ i ∈ slots, (whole i).card) :=
      Nat.mul_le_mul_left rate covered
    _ = rate * split + ∑ i ∈ slots, rate * (whole i).card := by
      rw [Nat.mul_add, Finset.mul_sum]
    _ ≤ rate * split + ∑ i ∈ slots, ((available i \ excluded i).card + (excluded i).card) :=
      Nat.add_le_add_left (Finset.sum_le_sum perSlot) _
    _ = rate * split + (∑ i ∈ slots, (available i \ excluded i).card) +
        ∑ i ∈ slots, (excluded i).card := by
      rw [Finset.sum_add_distrib, Nat.add_assoc]
    _ ≤ rate * split + (∑ i ∈ slots, (available i \ excluded i).card) + budget :=
      Nat.add_le_add_left deletion _
