-- Prove2me | solution 1 for AirrW2GreedyTreeDist.completeTree_connected
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:26:42.864954+00:00
-- url     : https://prove2.me/submissions/9c694a1c-73e7-447f-aa70-63623e1e9ae3

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist

open SimpleGraph Finset
open AirrW2GreedyTreeDist

theorem solution (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 2 ≤ Δ) :
    (completeTree n Δ).Connected := by
  have hreach0 : ∀ k : ℕ, (hk : k < n) → (completeTree n Δ).Reachable ⟨k, hk⟩ ⟨0, hn⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact Reachable.refl _
      · set p := completeTreeParent Δ k
        have hp_lt : p < k := by
          unfold p completeTreeParent
          split_ifs with hle
          · omega
          · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        have hp_n : p < n := lt_trans hp_lt hk
        have hadj : (completeTree n Δ).Adj ⟨k, hk⟩ ⟨p, hp_n⟩ := Or.inr ⟨Nat.pos_of_ne_zero hk0, rfl⟩
        exact hadj.reachable.trans (ih p hp_lt hp_n)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  exact (hreach0 u.val u.isLt).trans (hreach0 v.val v.isLt).symm
