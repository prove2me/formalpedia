-- Prove2me | solution 1 for HollandLeinhardt.card_filter_inter_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:32:57.828149+00:00
-- url     : https://prove2.me/submissions/28ad3490-2f4f-410f-b90f-5828fd821729

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution {k : ℕ} (K : Finset V) (hK : #K = k) (j : ℕ) :
    #{L ∈ subsets V k | #(K ∩ L) = j} = k.choose j * (Fintype.card V - k).choose (k - j) := by
  rcases lt_or_ge k j with hjk | hjk
  · rw [Nat.choose_eq_zero_of_lt hjk, zero_mul, card_eq_zero, filter_eq_empty_iff]
    intro L _ h
    have := card_le_card (inter_subset_left : K ∩ L ⊆ K)
    omega
  have hc : #Kᶜ = Fintype.card V - k := by rw [card_compl, hK]
  rw [← hK, ← card_powersetCard, hK, ← hc, ← card_powersetCard, ← card_product]
  symm
  refine card_nbij' (fun p => p.1 ∪ p.2) (fun L => (K ∩ L, L \ K)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := h
    have hdisj : Disjoint A B := disjoint_of_subset_left hA
      (disjoint_of_subset_right hB disjoint_compl_right)
    have hKB : K ∩ B = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hx hxB; exact (mem_compl.mp (hB hxB)) hx
    have hKA : K ∩ A = A := inter_eq_right.mpr hA
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and]
    refine ⟨by rw [card_union_of_disjoint hdisj]; omega, ?_⟩
    rw [inter_union_distrib_left, hKB, union_empty, hKA, hAc]
  · intro L hL
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and] at hL
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hL.2⟩, ?_, ?_⟩
    · intro x hx; simp only [mem_sdiff] at hx; exact mem_compl.mpr hx.2
    · have := card_sdiff_add_card_inter L K
      rw [inter_comm] at this; omega
  · rintro ⟨A, B⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hA, -⟩, hB, -⟩ := h
    simp only [Prod.mk.injEq]
    constructor
    · ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx, hx' | hx'⟩
        · exact hx'
        · exact absurd hx (mem_compl.mp (hB hx'))
      · intro hx; exact ⟨hA hx, Or.inl hx⟩
    · ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx' | hx', hx⟩
        · exact absurd (hA hx') hx
        · exact hx'
      · intro hx; exact ⟨Or.inr hx, mem_compl.mp (hB hx)⟩
  · intro L _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
