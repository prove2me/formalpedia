-- Prove2me | solution 1 for CuiWangWei2026.coverage_class
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:14.190234+00:00
-- url     : https://prove2.me/submissions/4f0e9446-4e96-4d6f-b3c5-8ab3dbcef10c

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (v : Valuations n m) (hv : IsWeightedCoverage v) :
    IsMonotoneVal v ∧ IsNonnegVal v ∧ IsSubmodularVal v := by
  obtain ⟨F, w, C, hw, hvw⟩ := hv
  refine ⟨fun i S T hST => ?_, fun i S => ?_, fun i S T => ?_⟩
  · rw [hvw, hvw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset_biUnion_of_subset_left _ hST) (fun f _ _ => hw f)
  · rw [hvw]; exact Finset.sum_nonneg (fun f _ => hw f)
  · rw [hvw, hvw, hvw, hvw, Finset.union_biUnion]
    have h1 : (S ∩ T).biUnion (C i) ⊆ S.biUnion (C i) ∩ T.biUnion (C i) := by
      intro f hf
      simp only [Finset.mem_biUnion, Finset.mem_inter] at hf ⊢
      obtain ⟨g, ⟨hgS, hgT⟩, hf⟩ := hf
      exact ⟨⟨g, hgS, hf⟩, ⟨g, hgT, hf⟩⟩
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 (fun f _ _ => hw f)
    have h3 := Finset.sum_union_inter (s₁ := S.biUnion (C i)) (s₂ := T.biUnion (C i)) (f := w)
    linarith


