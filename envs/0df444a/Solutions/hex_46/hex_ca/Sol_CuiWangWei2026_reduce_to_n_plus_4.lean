-- Prove2me | solution 1 for CuiWangWei2026.reduce_to_n_plus_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:36:39.741103+00:00
-- url     : https://prove2.me/submissions/1a027eb1-c132-40a3-9627-7f77395ba3a7

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n : ℕ)
    (h4 : ∀ v : Valuations n (n + 4), IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v)
    (m : ℕ) (hm : m ≤ n + 4) (v : Valuations n m) (hv : IsMonotoneVal v)
    (hnn : IsNonnegVal v) : HasCompleteEFX v := by
  have PAD : ∀ (m' : ℕ) (hmm : m ≤ m'), HasCompleteEFX (fun i (S : Finset (Fin m')) =>
      v i (univ.filter fun g : Fin m => Fin.castLE hmm g ∈ S)) → HasCompleteEFX v := by
    intro m' hmm hpad
    obtain ⟨Y, ⟨hYA, hYC⟩, hYE⟩ := hpad
    refine ⟨fun i => univ.filter fun g : Fin m => Fin.castLE hmm g ∈ Y i, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      rw [Finset.disjoint_left]
      intro g ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Finset.disjoint_left.mp (hYA hab) ha hb
    · intro g
      obtain ⟨i, hi⟩ := hYC (Fin.castLE hmm g)
      exact ⟨i, by simpa using hi⟩
    · intro i j g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have h := hYE i j _ hg
      have e : (univ.filter fun x : Fin m => Fin.castLE hmm x ∈ (Y j).erase (Fin.castLE hmm g)) = (univ.filter fun x : Fin m => Fin.castLE hmm x ∈ Y j).erase g := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.castLE_inj]
      simp only at h
      rw [e] at h
      exact h
  apply PAD (n + 4) hm
  apply h4
  · intro i S T hST
    apply hv i
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hST hx
  · intro i S; exact hnn i _


