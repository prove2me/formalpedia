-- Prove2me | solution 1 for FranklWang2026.cross_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:03:03.008294+00:00
-- url     : https://prove2.me/submissions/43d2ef6a-389b-4a8b-b23e-d784c524529d

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (X : Finset α) (G H : Finset (Finset α))
    (hG : ∀ A ∈ G, A ⊆ X) (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    G.card + H.card ≤ 2 ^ X.card ∧
      (G.Nonempty → H.Nonempty → G.card + H.card = 2 ^ X.card →
        ∃ A ∈ G, ∃ B ∈ H, (A ∪ B).card + 1 = X.card) := by
  classical
  have hsub : ∀ B ∈ H, X \ (X \ B) = B := fun B hB => Finset.sdiff_sdiff_eq_self (hH B hB)
  set H' := H.image (fun B => X \ B) with hH'
  have hcardH' : H'.card = H.card := Finset.card_image_of_injOn (by
    intro B hB C hC h
    simp only at h
    rw [← hsub B (Finset.mem_coe.mp hB), ← hsub C (Finset.mem_coe.mp hC), h])
  have hdisj : Disjoint G H' := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA'
    exact hc _ hA B hB (Finset.sdiff_union_of_subset (hH B hB))
  have hU : G ∪ H' ⊆ X.powerset := by
    intro A hA
    rw [Finset.mem_powerset]
    rcases Finset.mem_union.mp hA with h | h
    · exact hG A h
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h
      exact Finset.sdiff_subset
  have hle : G.card + H.card ≤ 2 ^ X.card := by
    rw [← hcardH', ← Finset.card_union_of_disjoint hdisj, ← Finset.card_powerset]
    exact Finset.card_le_card hU
  refine ⟨hle, ?_⟩
  intro hGn hHn heq
  have hUeq : G ∪ H' = X.powerset := Finset.eq_of_subset_of_card_le hU (by
    rw [Finset.card_union_of_disjoint hdisj, hcardH', Finset.card_powerset, heq])
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := Finset.exists_max_image (G ×ˢ H) (fun p => (p.1 ∪ p.2).card)
    (hGn.product hHn)
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
  simp only at hA hB
  refine ⟨A, hA, B, hB, ?_⟩
  have hsubX : A ∪ B ⊆ X := Finset.union_subset (hG A hA) (hH B hB)
  have hne : A ∪ B ≠ X := hc A hA B hB
  have hlt : (A ∪ B).card < X.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubX, hne⟩)
  by_contra hcon
  obtain ⟨x, hxX, hxAB⟩ : ∃ x ∈ X, x ∉ A ∪ B := by
    by_contra hh
    push_neg at hh
    exact hne (Finset.Subset.antisymm hsubX hh)
  have hmem : insert x A ∈ G ∪ H' := by
    rw [hUeq, Finset.mem_powerset]
    exact Finset.insert_subset hxX (hG A hA)
  rcases Finset.mem_union.mp hmem with h | h
  · have := hmax (insert x A, B) (Finset.mem_product.mpr ⟨h, hB⟩)
    simp only at this
    rw [Finset.insert_union, Finset.card_insert_of_notMem hxAB] at this
    omega
  · obtain ⟨B', hB', hBe⟩ := Finset.mem_image.mp h
    have := hmax (A, B') (Finset.mem_product.mpr ⟨hA, hB'⟩)
    simp only at this
    have hAX := hG A hA
    have hxA : x ∉ A := fun h => hxAB (Finset.mem_union_left _ h)
    have hB'e : B' = X \ (insert x A) := by rw [← hBe, hsub B' hB']
    have hAB' : A ∪ B' = X.erase x := by
      rw [hB'e]
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hy | ⟨hy, hy2⟩)
        · exact ⟨fun e => hxA (e ▸ hy), hAX hy⟩
        · exact ⟨fun e => hy2 (Or.inl e), hy⟩
      · rintro ⟨hy1, hy2⟩
        by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · exact Or.inr ⟨hy2, fun h => h.elim hy1 hyA⟩
    rw [hAB', Finset.card_erase_of_mem hxX] at this
    omega


