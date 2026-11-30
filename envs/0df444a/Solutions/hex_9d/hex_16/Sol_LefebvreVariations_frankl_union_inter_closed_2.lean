-- Prove2me | solution 2 for LefebvreVariations.frankl_union_inter_closed
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:26:15.129877+00:00
-- url     : https://prove2.me/submissions/484eeb32-65cc-4d77-b898-569d5c31ff28

import Mathlib
import Definitions.hex_fe.hex_c3.Def_TenChallenges_Challenge_09

/-!
Informal proof (distributive-lattice case of Frankl's conjecture; Poonen 1992).
* `F` is nonempty and `F ≠ {∅}`, so `F` has a nonempty member. Take a nonempty member `B`
  of least cardinality and `x ∈ B`.
* For `A ∈ F` with `x ∉ A`: `A ∩ B ∈ F` and `A ∩ B ⊆ B`. If `A ∩ B` were nonempty, minimality
  gives `|B| ≤ |A ∩ B|`, so `A ∩ B = B` and `x ∈ A`, a contradiction. So `A` and `B` are
  disjoint and `A = (A ∪ B) \ B`.
* Hence `A ↦ A ∪ B` maps the members avoiding `x` injectively into the members containing `x`
  (`A ∪ B ∈ F` by union-closure). So `|F| = #avoid + #contain ≤ 2 · occurrences F x`, and
  `density F x = occurrences F x / |F| ≥ 1/2` since `|F| ≥ 1`.
-/

theorem solution {U : Type*} [DecidableEq U] (F : Finset (Finset U))
    (hU : IsUnionClosed F)
    (hI : ∀ ⦃A B : Finset U⦄, A ∈ F → B ∈ F → A ∩ B ∈ F)
    (hne : Nondegenerate F) :
    ∃ x, density F x ≥ (1 / 2 : ℚ) := by
  obtain ⟨hF0, hF1⟩ := hne
  have hGne : (F.filter fun A => A.Nonempty).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hF1
    ext A
    simp only [Finset.mem_singleton]
    constructor
    · intro hA
      exact Finset.not_nonempty_iff_eq_empty.1 (h hA)
    · rintro rfl
      obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.2 hF0
      have := Finset.not_nonempty_iff_eq_empty.1 (h hA)
      exact this ▸ hA
  obtain ⟨B, hBG, hBmin⟩ := (F.filter fun A => A.Nonempty).exists_min_image Finset.card hGne
  rw [Finset.mem_filter] at hBG
  obtain ⟨x, hxB⟩ := hBG.2
  refine ⟨x, ?_⟩
  have disj : ∀ A ∈ F, x ∉ A → Disjoint A B := by
    intro A hA hxA
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hAB
    have hmem : A ∩ B ∈ F.filter fun A => A.Nonempty :=
      Finset.mem_filter.2 ⟨hI hA hBG.1, Finset.nonempty_iff_ne_empty.2 hAB⟩
    have heq : A ∩ B = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hBmin _ hmem)
    exact hxA (Finset.inter_subset_left (heq.symm ▸ hxB : x ∈ A ∩ B))
  have key : (F.filter fun A => ¬ x ∈ A).card ≤ (F.filter fun A => x ∈ A).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ B)
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hU hA.1 hBG.1, Finset.mem_union_right _ hxB⟩
    · intro A1 hA1 A2 hA2 h12
      rw [Finset.mem_coe, Finset.mem_filter] at hA1 hA2
      have e1 := Finset.union_sdiff_cancel_right (disj A1 hA1.1 hA1.2)
      have e2 := Finset.union_sdiff_cancel_right (disj A2 hA2.1 hA2.2)
      simp only at h12
      rw [← e1, ← e2, h12]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hcard : 1 ≤ F.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hF0)
  have h2 : F.card ≤ 2 * occurrences F x := by
    unfold occurrences
    omega
  unfold density
  rw [max_eq_right (by exact_mod_cast hcard), ge_iff_le,
    le_div_iff₀ (by exact_mod_cast hcard)]
  have h2q : (F.card : ℚ) ≤ 2 * (occurrences F x : ℚ) := by exact_mod_cast h2
  linarith
