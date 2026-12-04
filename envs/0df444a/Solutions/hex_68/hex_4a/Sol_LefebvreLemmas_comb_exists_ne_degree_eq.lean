-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_ne_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:07.27841+00:00
-- url     : https://prove2.me/submissions/f288fc61-6861-4770-b327-8cb13ace0fa9

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ u v, u ≠ v ∧ G.degree u = G.degree v := by
  by_contra! hinj
  have hlt : ∀ u, G.degree u < n := fun u => by simpa using G.degree_lt_card_verts u
  let f : Fin n → Fin n := fun u => ⟨G.degree u, hlt u⟩
  have hf : Function.Injective f := fun u v h => by
    by_contra hne
    exact hinj u v hne (congrArg Fin.val h)
  have hs : Function.Surjective f := Finite.surjective_of_injective hf
  obtain ⟨u, hu⟩ := hs ⟨0, by omega⟩
  obtain ⟨v, hv⟩ := hs ⟨n - 1, by omega⟩
  have hu0 : G.degree u = 0 := congrArg Fin.val hu
  have hv1 : G.degree v = n - 1 := congrArg Fin.val hv
  have huv : u ≠ v := by
    intro h
    subst h
    omega
  -- a vertex of degree n - 1 is adjacent to every other vertex
  have hvu : G.Adj v u := by
    by_contra hna
    have hsub : G.neighborFinset v ⊆ (Finset.univ.erase v).erase u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ _⟩⟩
      rintro rfl
      exact hna hw
    have hc := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hpos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hvu.symm⟩
  omega
