-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.nonheavy_child_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:41.585342+00:00
-- url     : https://prove2.me/submissions/6385ae7b-384b-43d8-aabc-26ab5ddfbfc5

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {α ι : Type} [DecidableEq α] [DecidableEq ι] (children : Finset ι) (part : ι → Finset α)
    (hdisj : ∀ i ∈ children, ∀ j ∈ children, i ≠ j → Disjoint (part i) (part j))
    (H C : ι) (hH : H ∈ children) (hC : C ∈ children) (hne : C ≠ H)
    (hheavy : ∀ i ∈ children, (part i).card ≤ (part H).card) :
    2 * (part C).card ≤ (children.biUnion part).card := by
  have hcard : (children.biUnion part).card = children.sum fun i => (part i).card :=
    card_biUnion fun i hi j hj hij => hdisj i hi j hj hij
  rw [hcard]
  have hsub : ({C, H} : Finset ι) ⊆ children := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h2 : ({C, H} : Finset ι).sum (fun i => (part i).card) ≤ children.sum fun i => (part i).card :=
    sum_le_sum_of_subset hsub
  rw [sum_pair hne] at h2
  have := hheavy C hC
  omega
