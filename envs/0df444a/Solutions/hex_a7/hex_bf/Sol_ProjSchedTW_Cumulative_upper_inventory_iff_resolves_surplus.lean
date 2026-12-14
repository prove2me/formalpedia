-- Prove2me | solution 1 for ProjSchedTW.Cumulative.upper_inventory_iff_resolves_surplus
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:00:55.4774+00:00
-- url     : https://prove2.me/submissions/dc1e0339-b067-4fa9-ab1e-7539a04590e1

import Mathlib
import Definitions.hex_a5.hex_8d.Def_ProjSchedTW_Cumulative_Model
set_option autoImplicit false
namespace ProjSchedTW.Cumulative

theorem exists_min {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (hRem : BoundsStraddleZero P) (k : K) (F : Finset (Fin (n + 2)))
    (hF : IsSurplusSet P k F) :
    ∃ F' : Finset (Fin (n + 2)), IsMinimalSurplusSet P k F' ∧
      (F'.filter (fun j => 0 < P.r j k)).Nonempty ∧
      F'.filter (fun j => 0 < P.r j k) ⊆ F.filter (fun j => 0 < P.r j k) ∧
      F.filter (fun j => P.r j k < 0) ⊆ F'.filter (fun j => P.r j k < 0) := by
  classical
  let C : Finset (Fin (n + 2)) → Prop := fun G =>
    IsSurplusSet P k G ∧ G.filter (fun j => 0 < P.r j k) ⊆ F.filter (fun j => 0 < P.r j k) ∧
      F.filter (fun j => P.r j k < 0) ⊆ G.filter (fun j => P.r j k < 0)
  let m : Finset (Fin (n + 2)) → ℕ := fun G =>
    (G.filter (fun j => 0 < P.r j k)).card +
      (Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ G)).card
  have hex : ∃ x, ∃ G, C G ∧ m G = x := ⟨_, F, ⟨hF, Finset.Subset.refl _, Finset.Subset.refl _⟩, rfl⟩
  obtain ⟨G, hG, hmG⟩ := Nat.find_spec hex
  have hmin : ∀ H, C H → Nat.find hex ≤ m H := fun H hH => Nat.find_min' hex ⟨H, hH, rfl⟩
  have hpos : (G.filter (fun j => 0 < P.r j k)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h1 : ∑ i ∈ G, P.r i k ≤ 0 := Finset.sum_nonpos (fun i hi => not_lt.mp (hne hi))
    have := (hRem k).2
    have := hG.1.2
    omega
  refine ⟨G, ⟨hG.1, ?_, ?_⟩, hpos, hG.2.1, hG.2.2⟩
  · rintro ⟨H, hHG, hH, hd⟩
    have hCH : C H := by
      refine ⟨hH, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact hG.2.1 (Finset.mem_filter.2 ⟨hHG.1 hj.1, hj.2⟩)
      · intro j hj
        have hjG := hG.2.2 hj
        rw [Finset.mem_filter] at hjG ⊢
        refine ⟨?_, hjG.2⟩
        by_contra hjH
        have := hd j (Finset.mem_sdiff.2 ⟨hjG.1, hjH⟩)
        omega
    have h1 : (H.filter (fun j => 0 < P.r j k)).card < (G.filter (fun j => 0 < P.r j k)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset_filter _ hHG.1, ?_⟩
      obtain ⟨j, hjG, hjH⟩ := Finset.exists_of_ssubset hHG
      intro heq
      have : j ∈ G.filter (fun j => 0 < P.r j k) := Finset.mem_filter.2 ⟨hjG, hd j (Finset.mem_sdiff.2 ⟨hjG, hjH⟩)⟩
      rw [← heq] at this
      exact hjH (Finset.mem_filter.1 this).1
    have h2 : (Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ H)).card ≤
        (Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ G)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, hj.2.1, fun hjG => ?_⟩
      have := hd j (Finset.mem_sdiff.2 ⟨hjG, hj.2.2⟩)
      have := hj.2.1
      omega
    have := hmin H hCH
    simp only [m] at this hmG
    omega
  · rintro ⟨H, hGH, hH, hd⟩
    have hCH : C H := by
      refine ⟨hH, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        have : j ∈ G := by
          by_contra hjG
          have := hd j (Finset.mem_sdiff.2 ⟨hj.1, hjG⟩)
          have := hj.2
          omega
        exact hG.2.1 (Finset.mem_filter.2 ⟨this, hj.2⟩)
      · intro j hj
        have hjG := hG.2.2 hj
        rw [Finset.mem_filter] at hjG ⊢
        exact ⟨hGH.1 hjG.1, hjG.2⟩
    have h1 : (H.filter (fun j => 0 < P.r j k)).card ≤ (G.filter (fun j => 0 < P.r j k)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_contra hjG
      have := hd j (Finset.mem_sdiff.2 ⟨hj.1, hjG⟩)
      have := hj.2
      omega
    have h2 : (Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ H)).card <
        (Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ G)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1, fun hjG => hj.2.2 (hGH.1 hjG)⟩
      · obtain ⟨j, hjH, hjG⟩ := Finset.exists_of_ssubset hGH
        intro heq
        have : j ∈ Finset.univ.filter (fun j => P.r j k < 0 ∧ j ∉ G) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hd j (Finset.mem_sdiff.2 ⟨hjH, hjG⟩), hjG⟩
        rw [← heq] at this
        exact (Finset.mem_filter.1 this).2.2 hjH
    have := hmin H hCH
    simp only [m] at this hmG
    omega


theorem main {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (h2121 : TotalDemandWithinBounds P) (hRem : BoundsStraddleZero P)
    (S : Fin (n + 2) → ℝ) (hS : IsSchedule S) :
    (∀ k : K, ∀ t : ℝ, 0 ≤ t → inventory P S k t ≤ P.Rup k) ↔ ResolvesSurplusSets P S := by
  classical
  constructor
  · intro h k F hF
    by_contra hno
    push_neg at hno
    have hno' : ∀ j ∈ F, ∀ i ∉ F, 0 < P.r j k → P.r i k < 0 → S j + (P.p j : ℝ) < S i := by
      intro j hj i hi h1 h2
      exact hno j hj i hi h1 h2
    have hne : (F.filter (fun j => 0 < P.r j k)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have h1 : ∑ i ∈ F, P.r i k ≤ 0 := Finset.sum_nonpos (fun i hi => not_lt.mp (hne hi))
      have := (hRem k).2
      have := hF.1.2
      omega
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image _ (fun j => S j + (P.p j : ℝ)) hne
    rw [Finset.mem_filter] at hj0
    have ht0 : 0 ≤ S j0 + (P.p j0 : ℝ) := by
      have := hS.2 j0
      have : (0:ℝ) ≤ (P.p j0 : ℝ) := Nat.cast_nonneg _
      linarith
    have hinv := h k _ ht0
    unfold inventory at hinv
    set A := activeSet P S k (S j0 + (P.p j0 : ℝ)) with hA
    have h1 : ∑ i ∈ F, P.r i k ≤ ∑ i ∈ F ∩ A, P.r i k := by
      rw [← Finset.sum_inter_add_sum_sdiff F A]
      have : ∑ i ∈ F \ A, P.r i k ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        rw [Finset.mem_sdiff] at hi
        by_contra hpos
        push_neg at hpos
        have := hmax i (Finset.mem_filter.2 ⟨hi.1, hpos⟩)
        apply hi.2
        rw [hA, activeSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨hpos, this⟩⟩
      omega
    have h2 : ∑ i ∈ A ∩ F, P.r i k ≤ ∑ i ∈ A, P.r i k := by
      rw [← Finset.sum_inter_add_sum_sdiff A F]
      have : 0 ≤ ∑ i ∈ A \ F, P.r i k := by
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_sdiff] at hi
        have hi1 := hi.1
        rw [hA, activeSet, Finset.mem_filter] at hi1
        rcases hi1.2 with ⟨hneg, hle⟩ | ⟨hpos, _⟩
        · exfalso
          have := hno' j0 hj0.1 i hi.2 hj0.2 hneg
          linarith
        · exact hpos.le
      omega
    rw [Finset.inter_comm] at h1
    have := hF.1.2
    omega
  · intro hRes k t ht
    by_contra hlt
    push_neg at hlt
    have hsur : IsSurplusSet P k (activeSet P S k t) := by
      refine ⟨?_, hlt⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      unfold inventory at hlt
      rw [hne] at hlt
      have := (hRem k).2
      simp at hlt
      omega
    obtain ⟨F', hmin, -, hpos, hneg⟩ := exists_min P hRem k _ hsur
    obtain ⟨j, hj, i, hi, hjp, hin, hle⟩ := hRes k F' hmin
    have hjA : j ∈ (activeSet P S k t).filter (fun j => 0 < P.r j k) := hpos (Finset.mem_filter.2 ⟨hj, hjp⟩)
    rw [Finset.mem_filter, activeSet, Finset.mem_filter] at hjA
    have hjt : S j + (P.p j : ℝ) ≤ t := by
      rcases hjA.1.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    have hiA : i ∈ (activeSet P S k t).filter (fun j => P.r j k < 0) := by
      rw [Finset.mem_filter, activeSet, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, Or.inl ⟨hin, by linarith⟩⟩, hin⟩
    exact hi (Finset.mem_filter.1 (hneg hiA)).1

end ProjSchedTW.Cumulative

open ProjSchedTW.Cumulative in
theorem solution {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (h2121 : TotalDemandWithinBounds P) (hRem : BoundsStraddleZero P)
    (S : Fin (n + 2) → ℝ) (hS : IsSchedule S) :
    (∀ k : K, ∀ t : ℝ, 0 ≤ t → inventory P S k t ≤ P.Rup k) ↔ ResolvesSurplusSets P S :=
  main P h2121 hRem S hS
