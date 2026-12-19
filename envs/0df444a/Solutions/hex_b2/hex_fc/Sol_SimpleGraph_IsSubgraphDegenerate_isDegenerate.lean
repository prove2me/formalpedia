-- Prove2me | solution 1 for SimpleGraph.IsSubgraphDegenerate.isDegenerate
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.775788+00:00
-- url     : https://prove2.me/submissions/b183a142-429f-4cb3-a6e8-7dd191d94502

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_8e.hex_1e.Thm_SimpleGraph_isDegenerate_iff_exists_equiv_fin
import Theorems.hex_5d.hex_41.Thm_SimpleGraph_exists_isDegeneracyOrdering_induce_finset

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

/-- Graph isomorphisms transport degeneracy orderings. -/
theorem Iso.isDegeneracyOrdering_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d n : ℕ} {ord : Fin n ≃ V} :
    H.IsDegeneracyOrdering d (ord.trans e.toEquiv) ↔ G.IsDegeneracyOrdering d ord := by
  simp only [SimpleGraph.isDegeneracyOrdering_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    e.map_adj_iff]

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V W : Type*}
theorem solution [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ord, hord⟩ :=
    exists_isDegeneracyOrdering_induce_finset h (Fintype.card V) Finset.univ Finset.card_univ
  rw [isDegenerate_iff_exists_equiv_fin]
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]; exact G.induceUnivIso
  exact ⟨Fintype.card V, ord.trans hiso.toEquiv, hiso.isDegeneracyOrdering_iff.mpr hord⟩
