-- Prove2me | solution 1 for ProjSchedTW.Cumulative.exists_minimal_surplus_set
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:57:39.829217+00:00
-- url     : https://prove2.me/submissions/efd28a68-760b-4533-bbcd-9ed4c666803d

import Mathlib
import Definitions.hex_a5.hex_8d.Def_ProjSchedTW_Cumulative_Model
set_option autoImplicit false
namespace ProjSchedTW.Cumulative

theorem main {n : ℕ} {K : Type} (P : CumulativeProject n K)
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

end ProjSchedTW.Cumulative

open ProjSchedTW.Cumulative in
theorem solution {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (hRem : BoundsStraddleZero P) (k : K) (F : Finset (Fin (n + 2)))
    (hF : IsSurplusSet P k F) :
    ∃ F' : Finset (Fin (n + 2)), IsMinimalSurplusSet P k F' ∧
      (F'.filter (fun j => 0 < P.r j k)).Nonempty ∧
      F'.filter (fun j => 0 < P.r j k) ⊆ F.filter (fun j => 0 < P.r j k) ∧
      F.filter (fun j => P.r j k < 0) ⊆ F'.filter (fun j => P.r j k < 0) :=
  main P hRem k F hF
