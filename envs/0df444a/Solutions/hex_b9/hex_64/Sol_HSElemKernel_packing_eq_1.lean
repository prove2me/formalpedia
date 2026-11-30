-- Prove2me | solution 1 for HSElemKernel.packing_eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:35:48.824815+00:00
-- url     : https://prove2.me/submissions/574a4495-0ad0-4c7b-a97b-5296bdab06bf

import Mathlib
import Definitions.hex_34.hex_f3.Def_HSElemKernel_IsDHS
import Definitions.hex_87.hex_19.Def_HSElemKernel_IsYes

open HSElemKernel

theorem solution (d : ℕ) (I : HSInstance) (hI : IsDHS d I) (P : Finset (Finset (Fin I.n)))
    (hPS : P ⊆ I.S) (hdisj : (P : Set (Finset (Fin I.n))).PairwiseDisjoint id)
    (hmax : ∀ P' : Finset (Finset (Fin I.n)), P ⊆ P' → P' ⊆ I.S →
      (P' : Set (Finset (Fin I.n))).PairwiseDisjoint id → P' = P) :
    (I.k < P.card → ¬ IsYes I) ∧ (P.biUnion id).card ≤ d * P.card ∧
      (∅ ∉ I.S → ∀ A ∈ I.S, (A ∩ P.biUnion id).Nonempty) ∧
      (∅ ∉ I.S → ∀ A ∈ I.S, (A \ P.biUnion id).card ≤ d - 1) := by
  classical
  -- every input set meets the union of a maximal packing (when ∅ ∉ S)
  have hmeet : ∅ ∉ I.S → ∀ A ∈ I.S, (A ∩ P.biUnion id).Nonempty := by
    intro h0 A hA
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact h0 hA
    have hAP : A ∉ P := by
      intro hAP
      obtain ⟨x, hx⟩ := hAne
      have : x ∈ A ∩ P.biUnion id := Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨A, hAP, hx⟩⟩
      rw [hne] at this; simp at this
    have hdisjA : ∀ B ∈ P, Disjoint A B := by
      intro B hB
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have : x ∈ A ∩ P.biUnion id := Finset.mem_inter.mpr ⟨hxA, Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩⟩
      rw [hne] at this; simp at this
    have hins := hmax (insert A P) (Finset.subset_insert _ _)
      (Finset.insert_subset hA hPS) (by
        rw [Finset.coe_insert]
        refine hdisj.insert ?_
        intro B hB _
        exact hdisjA B hB)
    exact hAP (hins ▸ Finset.mem_insert_self A P)
  refine ⟨?_, ?_, hmeet, ?_⟩
  · rintro hk ⟨Z, hZk, hZ⟩
    have hcard : P.card ≤ Z.card := by
      have hd' : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (Z ∩ x) (Z ∩ y) := by
        intro x hx y hy hxy
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (hdisj hx hy hxy)
      have hcb := Finset.card_biUnion hd'
      have hsub : P.biUnion (fun A => Z ∩ A) ⊆ Z :=
        Finset.biUnion_subset.mpr (fun A _ => Finset.inter_subset_left)
      have hle := Finset.card_le_card hsub
      have hsum : P.card ≤ ∑ u ∈ P, (Z ∩ u).card := by
        calc P.card = ∑ u ∈ P, 1 := by simp
          _ ≤ ∑ u ∈ P, (Z ∩ u).card :=
            Finset.sum_le_sum (fun u hu => (hZ u (hPS hu)).card_pos)
      rw [hcb] at hle
      exact hsum.trans hle
    omega
  · calc (P.biUnion id).card ≤ P.card * d :=
          Finset.card_biUnion_le_card_mul P id d (fun A hA => hI A (hPS hA))
      _ = d * P.card := Nat.mul_comm _ _
  · intro h0 A hA
    have h1 := hmeet h0 A hA
    have h2 := Finset.card_sdiff_add_card_inter A (P.biUnion id)
    have h3 := hI A hA
    have h4 := h1.card_pos
    omega
