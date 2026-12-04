-- Prove2me | solution 1 for LefebvreLemmas.alg_union_two_proper_subgroups
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:06.32146+00:00
-- url     : https://prove2.me/submissions/7179fb75-56a0-465d-adf6-671427581833

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤) :
    ∃ g : G, g ∉ H ∧ g ∉ K := by
  classical
  have outside (S : Subgroup G) (hs : S ≠ ⊤) : ∃ x, x ∉ S := by
    by_contra hall
    push_neg at hall
    exact hs (top_unique (fun x _ => hall x))
  obtain ⟨a, ha⟩ := outside H hH
  obtain ⟨b, hb⟩ := outside K hK
  by_cases hak : a ∈ K
  · by_cases hbh : b ∈ H
    · exact ⟨a * b, fun h => ha ((H.mul_mem_cancel_right hbh).mp h), fun h => hb ((K.mul_mem_cancel_left hak).mp h)⟩
    · exact ⟨b, hbh, hb⟩
  · exact ⟨a, ha, hak⟩
