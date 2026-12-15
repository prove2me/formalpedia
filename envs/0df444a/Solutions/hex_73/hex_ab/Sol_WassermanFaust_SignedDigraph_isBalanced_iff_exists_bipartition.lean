-- Prove2me | solution 1 for WassermanFaust.SignedDigraph.isBalanced_iff_exists_bipartition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:14:17.615218+00:00
-- url     : https://prove2.me/submissions/d2c9b919-ebc1-4296-bd67-c1eb91080e6d

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_21.hex_4e.Thm_WassermanFaust_SignedGraph_isBalanced_iff_exists_bipartition

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

lemma negative_toSignedGraph (hD : D.SignsAgree) {u v : V} (h : D.arc u v) :
    D.toSignedGraph.negative s(u, v) = D.negative u v := by
  classical
  simp only [toSignedGraph, Sym2.lift_mk, h, decide_true, Bool.true_and]
  by_cases h' : D.arc v u
  · rw [hD u v h h']; simp [h']
  · simp [h']

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedDigraph
variable {V : Type*} (D : SignedDigraph V)
variable {D}
theorem solution (hD : D.SignsAgree) :
    D.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, u ≠ v → D.arc u v → (D.negative u v = true ↔ (u ∈ A ↔ v ∉ A)) := by
  rw [IsBalanced, SignedGraph.isBalanced_iff_exists_bipartition]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun u v huv h => ?_⟩
    rw [← negative_toSignedGraph hD h]
    exact hA u v ⟨huv, Or.inl h⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, fun u v ⟨huv, h⟩ => ?_⟩
    rcases h with h | h
    · rw [negative_toSignedGraph hD h]; exact hA u v huv h
    · rw [Sym2.eq_swap, negative_toSignedGraph hD h, hA v u huv.symm h]
      tauto
