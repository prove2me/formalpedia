-- Prove2me | solution 1 for WassermanFaust.SignedGraph.cluster_of_negCount
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.867079+00:00
-- url     : https://prove2.me/submissions/d9cdb1b4-a2d2-4693-85df-632f7c0a1984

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
theorem solution {r : Setoid V}
    (hr : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p = 0 → r u v) ∧ (S.negCount p = 1 → ¬ r u v) := by
  induction p with
  | nil => exact ⟨fun _ => r.refl _, fun h => absurd h (by simp [negCount_nil])⟩
  | @cons u w v ha p ih =>
    rw [negCount_cons]
    have := hr u w ha
    cases hn : S.negative s(u, w)
    · have huw : r u w := by simpa [hn] using this
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨fun h => r.trans huw (ih.1 h), fun h h' => ih.2 h (r.trans (r.symm huw) h')⟩
    · have huw : ¬ r u w := by simpa [hn] using this
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_imp_iff,
        Nat.add_eq_right, true_and]
      exact fun h h' => huw (r.trans h' (r.symm (ih.1 h)))
