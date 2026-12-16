-- Prove2me | solution 1 for CuiWangWei2026.pad_efx
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:36:19.395238+00:00
-- url     : https://prove2.me/submissions/a07ecd8b-e5f8-4962-b8d9-06b9f7bb1ff5

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m m' : ℕ) (hmm : m ≤ m') (v : Valuations n m)
    (hpad : HasCompleteEFX (fun i (S : Finset (Fin m')) =>
      v i (univ.filter fun g : Fin m => Fin.castLE hmm g ∈ S))) :
    HasCompleteEFX v := by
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


