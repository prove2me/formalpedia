-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.minimal_rooted_min_cuts_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:55:00.32085+00:00
-- url     : https://prove2.me/submissions/f2ae4cb6-d9f4-45a2-8527-02e2bc352030

import Mathlib
import Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧ M.card ≤ n - 1 := by
  intro M
  have hdisj : ∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ h1 S₂ h2 hne
    obtain ⟨m1, min1⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨m2, min2⟩ := (Finset.mem_filter.1 h2).2
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hI
    have hIne : (S₁ ∩ S₂).Nonempty := Finset.nonempty_iff_ne_empty.2 hI
    have hmin := (rooted_min_cuts_lattice G r w hw S₁ S₂ m1 m2 hIne).1
    have e1 := min1 _ hmin Finset.inter_subset_left
    have e2 := min2 _ hmin Finset.inter_subset_right
    exact hne (e1.symm.trans e2)
  refine ⟨hdisj, ?_⟩
  have hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb hab
    exact hdisj a ha b hb hab
  have hcard : (M.biUnion id).card = ∑ S ∈ M, S.card := Finset.card_biUnion hpd
  have hsub : M.biUnion id ⊆ Finset.univ.erase r := by
    intro v hv
    obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
    have := ((Finset.mem_filter.1 hS).2.1.1.2)
    exact Finset.mem_erase.2 ⟨fun h => this (h ▸ hvS), Finset.mem_univ _⟩
  have h1 : M.card ≤ ∑ S ∈ M, S.card := by
    calc M.card = ∑ S ∈ M, 1 := by simp
      _ ≤ ∑ S ∈ M, S.card := Finset.sum_le_sum fun S hS =>
          Finset.card_pos.2 (Finset.mem_filter.1 hS).2.1.1.1
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega
