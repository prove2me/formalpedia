-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.global_min_cut_extremal_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:57.945609+00:00
-- url     : https://prove2.me/submissions/c13b62a6-51a0-41f9-83cf-8a6d9d38a5bc

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hn : 2 ≤ n) :
    (∃ S, IsMinimumCut G w S) ∧
    (∀ v : Fin n, (∃ S, IsMinimumCut G w S ∧ v ∉ S) →
      ∃ S, IsMinimumCut G w S ∧ v ∉ S ∧ ∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
    (∀ v : Fin n, (∃ S, IsMinimumCut G w S ∧ v ∈ S) →
      ∃ S, IsMinimumCut G w S ∧ v ∈ S ∧ ∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  let C := Finset.univ.filter (fun S : Finset (Fin n) => IsCut S)
  have hC : C.Nonempty := ⟨{⟨0, by omega⟩}, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.singleton_nonempty _, fun h => by
      have : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := by
        rw [h]; exact Finset.mem_univ _
      rw [Finset.mem_singleton] at this
      exact h01 (by simpa using this.symm)⟩⟩
  obtain ⟨S₀, hS₀C, hS₀⟩ := C.exists_min_image (cutWeight G w) hC
  refine ⟨⟨S₀, (Finset.mem_filter.1 hS₀C).2, fun U hU =>
    hS₀ U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)⟩, ?_, ?_⟩
  · rintro v ⟨S₁, hS₁, hv⟩
    let F := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧ S ⊆ S₁)
    have hF : F.Nonempty := ⟨S₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₁, le_refl _⟩⟩
    obtain ⟨S, hSF, hSmin⟩ := F.exists_min_image Finset.card hF
    obtain ⟨-, hS, hsub⟩ := Finset.mem_filter.1 hSF
    refine ⟨S, hS, fun h => hv (hsub h), fun S' hS' hss => ?_⟩
    exact Finset.eq_of_subset_of_card_le hss
      (hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', hss.trans hsub⟩))
  · rintro v ⟨S₁, hS₁, hv⟩
    let F := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧ S₁ ⊆ S)
    have hF : F.Nonempty := ⟨S₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₁, le_refl _⟩⟩
    obtain ⟨S, hSF, hSmax⟩ := F.exists_max_image Finset.card hF
    obtain ⟨-, hS, hsub⟩ := Finset.mem_filter.1 hSF
    refine ⟨S, hS, hsub hv, fun S' hS' hss => ?_⟩
    exact (Finset.eq_of_subset_of_card_le hss
      (hSmax S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', hsub.trans hss⟩))).symm
