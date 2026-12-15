-- Prove2me | solution 1 for WassermanFaust.SignedGraph.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:12:27.489315+00:00
-- url     : https://prove2.me/submissions/b1b0e2b8-e96f-4e6c-9956-b0a3dc081e18

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_3e.hex_6e.Thm_WassermanFaust_SignedGraph_isClusterable_iff

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

theorem isClusterableFin_iff [Finite V] : S.IsClusterableFin ↔ S.IsClusterable := by
  constructor
  · rintro ⟨n, c, hc⟩
    exact ⟨Setoid.ker c, fun u v huv => by rw [hc u v huv]; rfl⟩
  · rintro ⟨r, hr⟩
    classical
    have : Fintype (Quotient r) := Fintype.ofFinite _
    let e := Fintype.equivFin (Quotient r)
    refine ⟨_, fun v => e ⟦v⟧, fun u v huv => ?_⟩
    rw [hr u v huv, Ne, e.injective.eq_iff, Quotient.eq]

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution [Finite V] :
    S.IsClusterableFin ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by
  rw [isClusterableFin_iff, isClusterable_iff]
