-- Prove2me | solution 1 for LefebvreVariations.frankl_union_inter_closed
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T14:20:22.927783+00:00
-- url     : https://prove2.me/submissions/df4b9a34-707d-418c-a6d8-1e7528f306da

import Mathlib
import Definitions.hex_fe.hex_c3.Def_TenChallenges_Challenge_09

set_option autoImplicit false

theorem solution {U : Type*} [DecidableEq U] (F : Finset (Finset U))
    (hU : IsUnionClosed F)
    (hI : ∀ ⦃A B : Finset U⦄, A ∈ F → B ∈ F → A ∩ B ∈ F)
    (hne : Nondegenerate F) :
    ∃ x, density F x ≥ (1 / 2 : ℚ) := by
  obtain ⟨hF0, hF1⟩ := hne
  -- a nonempty member
  have hex : (F.filter fun A => A.Nonempty).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have hall : ∀ A ∈ F, A = ∅ := fun A hA => Finset.not_nonempty_iff_eq_empty.1 (hcon hA)
    obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.2 hF0
    have hmem : (∅ : Finset U) ∈ F := by
      rw [← hall A hA]
      exact hA
    exact hF1 (Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, hall⟩)
  -- a nonempty member of least cardinality
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image _ Finset.card hex
  obtain ⟨hBF, hBne⟩ := Finset.mem_filter.1 hB
  obtain ⟨x, hx⟩ := hBne
  refine ⟨x, ?_⟩
  -- members avoiding `x` are disjoint from `B`
  have hdisj : ∀ A ∈ F, x ∉ A → Disjoint A B := by
    intro A hA hxA
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hcon
    have hne' : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.2 hcon
    have h1 := hmin (A ∩ B) (Finset.mem_filter.2 ⟨hI hA hBF, hne'⟩)
    have h2 : (A ∩ B).card < B.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.2 ?_)
      exact ⟨x, hx, fun h => hxA (Finset.mem_inter.1 h).1⟩
    omega
  -- the injection `A ↦ A ∪ B`
  have hle : (F.filter fun A => x ∉ A).card ≤ (F.filter fun A => x ∈ A).card := by
    refine Finset.card_le_card_of_injOn (fun A => A ∪ B) ?_ ?_
    · intro A hA
      obtain ⟨hAF, hxA⟩ := Finset.mem_filter.1 hA
      exact Finset.mem_filter.2 ⟨hU hAF hBF, Finset.mem_union_right _ hx⟩
    · intro A1 hA1 A2 hA2 heq
      obtain ⟨hA1F, hx1⟩ := Finset.mem_filter.1 hA1
      obtain ⟨hA2F, hx2⟩ := Finset.mem_filter.1 hA2
      have e1 := Finset.union_sdiff_cancel_right (hdisj A1 hA1F hx1)
      have e2 := Finset.union_sdiff_cancel_right (hdisj A2 hA2F hx2)
      have heq' : A1 ∪ B = A2 ∪ B := heq
      rw [← e1, heq', e2]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hpos : 0 < F.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hF0)
  have hocc : F.card ≤ 2 * occurrences F x := by
    unfold occurrences
    omega
  unfold density
  have hmax : max 1 F.card = F.card := max_eq_right hpos
  have hposQ : (0 : ℚ) < (F.card : ℚ) := by exact_mod_cast hpos
  rw [ge_iff_le, show ((max 1 F.card : ℕ) : ℚ) = (F.card : ℚ) by rw [hmax]] 
  rw [le_div_iff₀ hposQ]
  have hocc' : (F.card : ℚ) ≤ 2 * (occurrences F x : ℚ) := by exact_mod_cast hocc
  linarith

