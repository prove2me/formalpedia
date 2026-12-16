-- Prove2me | solution 1 for CuiWangWei2026.efx_le_n
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:11.229248+00:00
-- url     : https://prove2.me/submissions/8a5f7e20-7a91-49e3-b9de-caf563090f44

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (hm : m ≤ n) (v : Valuations n m) (hv : IsMonotoneVal v) :
    HasCompleteEFX v := by
  refine ⟨fun i => Finset.univ.filter (fun g : Fin m => g.val = i.val), ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    rw [Finset.disjoint_left]
    intro g ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (Fin.ext (ha.symm.trans hb))
  · intro g
    exact ⟨⟨g.val, lt_of_lt_of_le g.2 hm⟩, by simp⟩
  · intro i j g hg
    have : (Finset.univ.filter (fun g : Fin m => g.val = j.val)).erase g = ∅ := by
      ext g'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hg'⟩
        exact absurd (Fin.ext (hg'.trans hg.symm)) hne
      · intro h; simp at h
    rw [this]
    exact hv i (Finset.empty_subset _)


