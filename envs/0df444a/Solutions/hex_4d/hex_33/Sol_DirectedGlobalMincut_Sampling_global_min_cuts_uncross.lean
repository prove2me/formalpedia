-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cuts_uncross
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:42.520709+00:00
-- url     : https://prove2.me/submissions/1e2c5c13-305e-4763-857d-a8947c4023fd

import Mathlib
import Theorems.hex_ca.hex_6f.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsMinimumCut G w S₁) (h₂ : IsMinimumCut G w S₂)
    (hne : (S₁ ∩ S₂).Nonempty) (hnu : S₁ ∪ S₂ ≠ Finset.univ) :
    IsMinimumCut G w (S₁ ∩ S₂) ∧ IsMinimumCut G w (S₁ ∪ S₂) := by
  have hi : IsCut (S₁ ∩ S₂) := ⟨hne, fun h => h₁.1.2 (by
    apply Finset.eq_univ_of_forall; intro v
    exact (Finset.mem_inter.1 (h ▸ Finset.mem_univ v)).1)⟩
  have hu : IsCut (S₁ ∪ S₂) := ⟨h₁.1.1.mono Finset.subset_union_left, hnu⟩
  have hsub := in_cut_submodular G w hw S₁ S₂
  have a1 := h₁.2 _ hi
  have a2 := h₁.2 _ hu
  have a5 := h₁.2 _ h₂.1
  have a6 := h₂.2 _ h₁.1
  refine ⟨⟨hi, fun U hU => ?_⟩, ⟨hu, fun U hU => ?_⟩⟩
  · have := h₁.2 U hU; linarith
  · have := h₁.2 U hU; linarith
