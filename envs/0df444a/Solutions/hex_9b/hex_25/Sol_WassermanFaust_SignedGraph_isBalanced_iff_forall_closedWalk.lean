-- Prove2me | solution 1 for WassermanFaust.SignedGraph.isBalanced_iff_forall_closedWalk
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:10:37.956114+00:00
-- url     : https://prove2.me/submissions/1bf5a0ca-f1da-4107-8a3c-a58a077fb347

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_ee.hex_1d.Thm_WassermanFaust_SignedGraph_cast_negCount_bypass

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_nil {u : V} : S.negCount (Walk.nil : S.graph.Walk u u) = 0 := rfl

/-- A path that starts and ends at the same node is trivial. -/
lemma Walk.IsPath.length_eq_zero {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsPath) :
    p.length = 0 := by
  cases p with
  | nil => rfl
  | cons h q =>
    exfalso
    have := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at this
    exact this.1 q.end_mem_support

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
theorem solution :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), S.IsPositive c := by
  refine ⟨fun hS u c => ?_, fun h u c _ => h u c⟩
  classical
  have hb := cast_negCount_bypass hS c
  have h0 : c.bypass.length = 0 := Walk.IsPath.length_eq_zero (Walk.bypass_isPath c)
  have : c.bypass.Nil := Walk.length_eq_zero_iff.mp h0
  rw [this.eq_nil, negCount_nil, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff_even] at hb
  exact hb
