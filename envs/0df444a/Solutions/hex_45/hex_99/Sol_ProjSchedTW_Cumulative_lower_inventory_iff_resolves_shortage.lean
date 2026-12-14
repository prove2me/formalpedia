-- Prove2me | solution 1 for ProjSchedTW.Cumulative.lower_inventory_iff_resolves_shortage
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:00:26.022675+00:00
-- url     : https://prove2.me/submissions/5f39dec4-dd60-4d42-90ac-f7de61059da8

import Mathlib
import Definitions.hex_a5.hex_8d.Def_ProjSchedTW_Cumulative_Model
set_option autoImplicit false
namespace ProjSchedTW.Cumulative

theorem exists_min {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (hRem : BoundsStraddleZero P) (k : K) (F : Finset (Fin (n + 2)))
    (hF : IsShortageSet P k F) :
    ∃ F' : Finset (Fin (n + 2)), IsMinimalShortageSet P k F' ∧
      (F'.filter (fun j => P.r j k < 0)).Nonempty ∧
      F'.filter (fun j => P.r j k < 0) ⊆ F.filter (fun j => P.r j k < 0) ∧
      F.filter (fun j => 0 < P.r j k) ⊆ F'.filter (fun j => 0 < P.r j k) := by
  classical
  let C : Finset (Fin (n + 2)) → Prop := fun G =>
    IsShortageSet P k G ∧ G.filter (fun j => P.r j k < 0) ⊆ F.filter (fun j => P.r j k < 0) ∧
      F.filter (fun j => 0 < P.r j k) ⊆ G.filter (fun j => 0 < P.r j k)
  let m : Finset (Fin (n + 2)) → ℕ := fun G =>
    (G.filter (fun j => P.r j k < 0)).card +
      (Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ G)).card
  have hex : ∃ x, ∃ G, C G ∧ m G = x := ⟨_, F, ⟨hF, Finset.Subset.refl _, Finset.Subset.refl _⟩, rfl⟩
  obtain ⟨G, hG, hmG⟩ := Nat.find_spec hex
  have hmin : ∀ H, C H → Nat.find hex ≤ m H := fun H hH => Nat.find_min' hex ⟨H, hH, rfl⟩
  have hpos : (G.filter (fun j => P.r j k < 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h1 : 0 ≤ ∑ i ∈ G, P.r i k := Finset.sum_nonneg (fun i hi => not_lt.mp (hne hi))
    have := (hRem k).1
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
    have h1 : (H.filter (fun j => P.r j k < 0)).card < (G.filter (fun j => P.r j k < 0)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset_filter _ hHG.1, ?_⟩
      obtain ⟨j, hjG, hjH⟩ := Finset.exists_of_ssubset hHG
      intro heq
      have : j ∈ G.filter (fun j => P.r j k < 0) := Finset.mem_filter.2 ⟨hjG, hd j (Finset.mem_sdiff.2 ⟨hjG, hjH⟩)⟩
      rw [← heq] at this
      exact hjH (Finset.mem_filter.1 this).1
    have h2 : (Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ H)).card ≤
        (Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ G)).card := by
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
    have h1 : (H.filter (fun j => P.r j k < 0)).card ≤ (G.filter (fun j => P.r j k < 0)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_contra hjG
      have := hd j (Finset.mem_sdiff.2 ⟨hj.1, hjG⟩)
      have := hj.2
      omega
    have h2 : (Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ H)).card <
        (Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ G)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1, fun hjG => hj.2.2 (hGH.1 hjG)⟩
      · obtain ⟨j, hjH, hjG⟩ := Finset.exists_of_ssubset hGH
        intro heq
        have : j ∈ Finset.univ.filter (fun j => 0 < P.r j k ∧ j ∉ G) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hd j (Finset.mem_sdiff.2 ⟨hjH, hjG⟩), hjG⟩
        rw [← heq] at this
        exact (Finset.mem_filter.1 this).2.2 hjH
    have := hmin H hCH
    simp only [m] at this hmG
    omega

theorem main {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (h2121 : TotalDemandWithinBounds P) (hRem : BoundsStraddleZero P)
    (S : Fin (n + 2) → ℝ) (hS : IsSchedule S) :
    (∀ k : K, ∀ t : ℝ, 0 ≤ t → P.Rlow k ≤ inventory P S k t) ↔ ResolvesShortageSets P S := by
  classical
  constructor
  · intro h k F hF
    have hsh := hF.1
    by_contra hcon
    push_neg at hcon
    have hN : (F.filter (fun j => P.r j k < 0)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have h1 : 0 ≤ ∑ i ∈ F, P.r i k := Finset.sum_nonneg (fun i hi => not_lt.mp (hne hi))
      have := (hRem k).1
      have := hsh.2
      omega
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image _ S hN
    rw [Finset.mem_filter] at hj0
    have hinv := h k (S j0) (hS.2 j0)
    unfold inventory at hinv
    set A := activeSet P S k (S j0) with hA
    have hmemA : ∀ i, i ∈ A ↔ (P.r i k < 0 ∧ S i ≤ S j0) ∨ (0 < P.r i k ∧ S i + (P.p i : ℝ) ≤ S j0) := by
      intro i; simp [hA, activeSet]
    have h1 : ∑ i ∈ A \ F, P.r i k ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rcases (hmemA i).1 hi.1 with h' | h'
      · exact h'.1.le
      · exact absurd (hcon j0 hj0.1 i hi.2 hj0.2 h'.1) (not_lt.mpr (by linarith [h'.2]))
    have h2 : 0 ≤ ∑ i ∈ F \ A, P.r i k := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_sdiff] at hi
      by_contra hneg
      push_neg at hneg
      apply hi.2
      rw [hmemA]
      left
      exact ⟨hneg, hmax i (Finset.mem_filter.2 ⟨hi.1, hneg⟩)⟩
    have e1 := Finset.sum_inter_add_sum_sdiff A F (fun i => P.r i k)
    have e2 := Finset.sum_inter_add_sum_sdiff F A (fun i => P.r i k)
    rw [Finset.inter_comm F A] at e2
    have := hsh.2
    omega
  · intro hres k t ht
    by_contra hlt
    push_neg at hlt
    unfold inventory at hlt
    set A := activeSet P S k t with hA
    have hmemA : ∀ i, i ∈ A ↔ (P.r i k < 0 ∧ S i ≤ t) ∨ (0 < P.r i k ∧ S i + (P.p i : ℝ) ≤ t) := by
      intro i; simp [hA, activeSet]
    have hAsh : IsShortageSet P k A := by
      refine ⟨?_, hlt⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at hlt
      have := (hRem k).1
      simp at hlt
      omega
    obtain ⟨F', hmin, -, hsub1, hsub2⟩ := exists_min P hRem k A hAsh
    obtain ⟨j, hjF, i, hiF, hj, hi, hle⟩ := hres k F' hmin
    have hjA : j ∈ A.filter (fun j => P.r j k < 0) := hsub1 (Finset.mem_filter.2 ⟨hjF, hj⟩)
    rw [Finset.mem_filter, hmemA] at hjA
    have hjt : S j ≤ t := by
      rcases hjA.1 with h' | h'
      · exact h'.2
      · exact absurd h'.1 (not_lt.mpr hj.le)
    have hiA : i ∈ A := (hmemA i).2 (Or.inr ⟨hi, by linarith⟩)
    have : i ∈ F' := (Finset.mem_filter.1 (hsub2 (Finset.mem_filter.2 ⟨hiA, hi⟩))).1
    exact hiF this

end ProjSchedTW.Cumulative

open ProjSchedTW.Cumulative in
theorem solution {n : ℕ} {K : Type} (P : CumulativeProject n K)
    (h2121 : TotalDemandWithinBounds P) (hRem : BoundsStraddleZero P)
    (S : Fin (n + 2) → ℝ) (hS : IsSchedule S) :
    (∀ k : K, ∀ t : ℝ, 0 ≤ t → P.Rlow k ≤ inventory P S k t) ↔ ResolvesShortageSets P S :=
  main P h2121 hRem S hS
