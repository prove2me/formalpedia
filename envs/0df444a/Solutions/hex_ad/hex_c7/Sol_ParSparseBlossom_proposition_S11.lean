-- Prove2me | solution 1 for ParSparseBlossom.proposition_S11
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:59.673778+00:00
-- url     : https://prove2.me/submissions/5d261bd7-87da-4b7c-b5cc-5c168ed8db19

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open ParSparseBlossom

theorem solution {V : Type*} (W : WGraph V) (N C C' : Set W.G.edgeSet) (d b : ℝ)
    (hdb : d ≤ b) (hC : W.EIsCluster N d b C) (hC' : W.EIsCluster N d b C') (hne : C ≠ C') :
    Disjoint C C' := by
  rw [Set.disjoint_left]
  intro e he he'
  have incl {A B : Set W.G.edgeSet} (hA : W.EIsCluster N d b A)
      (hB : W.EIsCluster N d b B) (ha : e ∈ A) (hb : e ∈ B) : A ⊆ B := by
    intro f hf
    by_contra hfb
    have hd := hA.2.1 f hf e ha
    exact hB.2.2 f ⟨hA.1 hf, hfb⟩ e hb ⟨hd.1, hd.2.trans hdb⟩
  exact hne (Set.Subset.antisymm (incl hC hC' he he') (incl hC' hC he' he))
