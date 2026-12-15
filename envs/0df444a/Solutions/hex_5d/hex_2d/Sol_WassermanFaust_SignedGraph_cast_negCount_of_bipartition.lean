-- Prove2me | solution 1 for WassermanFaust.SignedGraph.cast_negCount_of_bipartition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.847121+00:00
-- url     : https://prove2.me/submissions/ceea6198-18d5-4f42-be71-8aa034c3b3f6

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_nil {u : V} : S.negCount (Walk.nil : S.graph.Walk u u) = 0 := rfl

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

lemma cast_negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    (S.negCount (Walk.cons h p) : ZMod 2) = S.sgn s(u, v) + S.negCount p := by
  rw [negCount_cons, sgn]; split_ifs <;> push_cast <;> ring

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
theorem solution {A : Set V} [DecidablePred (· ∈ A)]
    (hA : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p : ZMod 2) = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) := by
  induction p with
  | nil => rw [negCount_nil, Nat.cast_zero]; split_ifs <;> decide
  | @cons u w v ha p ih =>
    rw [cast_negCount_cons, ih, sgn]
    have := hA u w ha
    by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> by_cases hv : v ∈ A <;>
      by_cases hn : S.negative s(u, w) = true <;> simp_all <;> decide
