-- Prove2me | solution 1 for LaminarOddCover.odd_iff_partition_within_budget
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:23:40.892481+00:00
-- url     : https://prove2.me/submissions/b87c403b-8ae2-4bb0-96aa-9dbef938b157

import Definitions.hex_c7.hex_18.Def_B66P0612

open LaminarOddCover

private theorem oddCover_nonemptyAt {α : Type*} [DecidableEq α] {domain : Finset α}
    {selected : Finset (Finset α)} (h : IsOddCover domain selected)
    {x : α} (hx : x ∈ domain) : ∃ block ∈ selected, x ∈ block := by
  have hodd := h x hx
  have hpos : 0 < (selected.filter fun block => x ∈ block).card := by
    have hne : (selected.filter fun block => x ∈ block).card ≠ 0 := by
      intro hz
      have := hodd
      simp [hz] at this
    omega
  obtain ⟨block, hblock⟩ := Finset.card_pos.mp hpos
  exact ⟨block, (Finset.mem_filter.mp hblock).1, (Finset.mem_filter.mp hblock).2⟩
/-- In a finite laminar family, the inclusion-maximal selected blocks cover the same points
as the original selection and are pairwise disjoint. -/
private theorem maximalBlocks_cover_disjoint {α : Type*} [DecidableEq α] (family selected : Finset (Finset α))
    (domain : Finset α)
    (hsub : selected ⊆ family) (hlam : Laminar family)
    (hcover : ∀ x ∈ domain, ∃ block ∈ selected, x ∈ block) :
    ∃ maximal : Finset (Finset α), maximal ⊆ selected ∧
      (∀ x ∈ domain, ∃ block ∈ maximal, x ∈ block) ∧
      (∀ A ∈ maximal, ∀ B ∈ maximal, A ≠ B → Disjoint A B) := by
  classical
  let maximal := selected.filter fun A => ∀ B ∈ selected, A ⊆ B → B ⊆ A
  refine ⟨maximal, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_filter.mp hA).1
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := hcover x hx
    have hAselected : A ∈ selected := hA
    have hsup : (selected.filter fun B => A ⊆ B).Nonempty := by
      refine ⟨A, Finset.mem_filter.mpr ⟨hAselected, subset_rfl⟩⟩
    obtain ⟨B, hB, hBmax⟩ := Finset.exists_max_image _ Finset.card hsup
    have hBsel : B ∈ selected := (Finset.mem_filter.mp hB).1
    have hAB : A ⊆ B := (Finset.mem_filter.mp hB).2
    have hBmaximal : ∀ C ∈ selected, B ⊆ C → C ⊆ B := by
      intro C hC hBC
      have hCin : C ∈ selected.filter fun D => A ⊆ D :=
        Finset.mem_filter.mpr ⟨hC, hAB.trans hBC⟩
      exact Finset.eq_of_subset_of_card_le hBC (hBmax C hCin) ▸ Finset.Subset.rfl
    refine ⟨B, Finset.mem_filter.mpr ⟨hBsel, hBmaximal⟩, ?_⟩
    exact hAB hxA
  · intro A hA B hB hne
    have hAsel := (Finset.mem_filter.mp hA).1
    have hBsel := (Finset.mem_filter.mp hB).1
    have hAlam : A ∈ family := hsub hAsel
    have hBlam : B ∈ family := hsub hBsel
    by_cases hdisj : Disjoint A B
    · exact hdisj
    · have hneInt : A ∩ B ≠ ∅ := by simpa only [Finset.disjoint_iff_inter_eq_empty] using hdisj
      rcases hlam hAlam hBlam hneInt with hAB | hBA
      · exact (hne (Finset.Subset.antisymm hAB ((Finset.mem_filter.mp hA).2 B hBsel hAB))).elim
      · exact (hne (Finset.Subset.antisymm ((Finset.mem_filter.mp hB).2 A hAsel hBA) hBA)).elim

theorem solution {α : Type*} [DecidableEq α] (family : Finset (Finset α)) (domain : Finset α)
    (cost : Finset α → ℝ) (hn : ∀ A ∈ family, 0 ≤ cost A) (hlam : LaminarOddCover.Laminar family) (budget : ℝ) :
    (∃ s ⊆ family, LaminarOddCover.IsOddCover domain s ∧ LaminarOddCover.totalCost cost s ≤ budget) ↔
    (∃ s ⊆ family, LaminarOddCover.IsPartitionCover domain s ∧ LaminarOddCover.totalCost cost s ≤ budget) := by
  classical
  constructor
  · rintro ⟨s,hs,ho,hcost⟩
    obtain ⟨t,ht,hcover,hd⟩ := maximalBlocks_cover_disjoint family s domain hs hlam
      (fun _ hx => oddCover_nonemptyAt ho hx)
    refine ⟨t,fun _ hh => hs (ht hh),?_,le_trans ?_ hcost⟩
    · intro x hx
      obtain ⟨a,ha,hxa⟩ := hcover x hx
      have heq : (t.filter (fun b => x ∈ b)) = {a} := by
        ext b; simp only [Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨hb,hxb⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hd b hb a ha hne) hxb hxa
        · rintro rfl; exact ⟨ha,hxa⟩
      rw [heq,Finset.card_singleton]
    · exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun a ha _ => hn a (hs ha))
  · rintro ⟨s,hs,hp,hc⟩
    exact ⟨s,hs,fun x hx => by rw [hp x hx]; exact ⟨0,rfl⟩,hc⟩
