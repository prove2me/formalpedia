-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.same_part_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:08.248135+00:00
-- url     : https://prove2.me/submissions/a6cb73da-8808-4046-9beb-fa1b253cdc3b

import Mathlib

set_option autoImplicit false

theorem solution {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (π : α → β)
    (m : ℕ) (hm : ∀ b, (S.filter (fun y => π y = b)).card ≤ m) :
    ((S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ π x.1 = π x.2)).card ≤ S.card * (m - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (fun x hx => (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)]
  rw [Finset.card_eq_sum_ones S, Finset.sum_mul, one_mul]
  refine Finset.sum_le_sum (fun a ha => ?_)
  have hsub : (((S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ π x.1 = π x.2)).filter
      (fun x => x.1 = a)).card ≤ ((S.filter (fun y => π y = π a)).erase a).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨⟨_, h2⟩, hne, hπ⟩, h1⟩ := hx
      subst h1
      simp only [Finset.coe_erase, Finset.coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      exact ⟨⟨h2, hπ.symm⟩, fun h => hne h.symm⟩
    · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have hmem : a ∈ S.filter (fun y => π y = π a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
  rw [Finset.card_erase_of_mem hmem] at hsub
  have := hm (π a)
  omega
