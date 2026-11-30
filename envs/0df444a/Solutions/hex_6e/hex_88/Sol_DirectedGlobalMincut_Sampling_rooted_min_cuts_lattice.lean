-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.rooted_min_cuts_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:03:09.809279+00:00
-- url     : https://prove2.me/submissions/e6c6caf6-f31c-45f7-ac28-80f22f1a57fd

import Mathlib
import Theorems.hex_ca.hex_6f.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsRootedMinimum G w r S₁) (h₂ : IsRootedMinimum G w r S₂)
    (hne : (S₁ ∩ S₂).Nonempty) :
    IsRootedMinimum G w r (S₁ ∩ S₂) ∧ IsRootedMinimum G w r (S₁ ∪ S₂) := by
  have hi : IsRootedCut r (S₁ ∩ S₂) := ⟨hne, fun h => h₁.1.2 (Finset.mem_inter.1 h).1⟩
  have hu : IsRootedCut r (S₁ ∪ S₂) := ⟨h₁.1.1.mono Finset.subset_union_left, fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact h₁.1.2 h
    · exact h₂.1.2 h⟩
  have hsub := in_cut_submodular G w hw S₁ S₂
  have a1 := h₁.2 _ hi
  have a2 := h₁.2 _ hu
  have a5 := h₁.2 _ h₂.1
  have a6 := h₂.2 _ h₁.1
  refine ⟨⟨hi, fun U hU => ?_⟩, ⟨hu, fun U hU => ?_⟩⟩
  · have := h₁.2 U hU; linarith
  · have := h₁.2 U hU; linarith
