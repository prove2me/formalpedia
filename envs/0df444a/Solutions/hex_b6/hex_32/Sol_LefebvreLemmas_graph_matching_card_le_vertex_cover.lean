-- Prove2me | solution 1 for LefebvreLemmas.graph_matching_card_le_vertex_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:54:58.99497+00:00
-- url     : https://prove2.me/submissions/0b1d6869-c614-46f0-8c9a-720b1d6dd081

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} (G : SimpleGraph V)
    {M : Finset (Sym2 V)} {C : Finset V}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f)
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) :
    M.card ≤ C.card := by
  classical
  have hsel (e : M) : ∃ v : C, v.val ∈ (e.val : Sym2 V) := by
    obtain ⟨e, he⟩ := e
    obtain ⟨u, w⟩ := e
    rcases hC u w (hM _ he) with hu | hw
    · exact ⟨⟨u, hu⟩, Sym2.mem_mk_left ..⟩
    · exact ⟨⟨w, hw⟩, Sym2.mem_mk_right ..⟩
  choose f hf using hsel
  have hi : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    exact hdisj _ e.property _ e'.property _ (hf e) (h.symm ▸ hf e')
  simpa using Fintype.card_le_of_injective f hi
