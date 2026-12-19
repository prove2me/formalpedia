-- Prove2me | solution 1 for SimpleGraph.isSubgraphDegenerate_of_connected_of_exists_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:32.032428+00:00
-- url     : https://prove2.me/submissions/b12a6491-4d8c-4d77-b26e-462020c742ba

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

section
open scoped Finset

namespace SimpleGraph

/-- Added for this project's Mathlib version. -/
theorem ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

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
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.IsSubgraphDegenerate (k - 1) := by
  obtain ⟨v₀, hv₀⟩ := hlt
  intro S _ hSne
  by_cases hv₀S : v₀ ∈ S
  · refine ⟨v₀, hv₀S, ?_⟩
    calc {w ∈ S | G.Adj v₀ w}.ncard
        ≤ (G.neighborSet v₀).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
      _ = G.degree v₀ := ncard_neighborSet G v₀
      _ ≤ k - 1 := Nat.le_sub_one_of_lt hv₀
  · obtain ⟨u, huS⟩ := hSne
    obtain ⟨p⟩ := hconn u v₀
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk p huS hv₀S
    refine ⟨x, hxS, ?_⟩
    have hlt' : {w ∈ S | G.Adj x w}.ncard < (G.neighborSet x).ncard :=
      Set.ncard_lt_ncard ⟨fun _ hw ↦ hw.2, fun hsub ↦ hyS (hsub hxy).1⟩ (Set.toFinite _)
    rw [ncard_neighborSet G x] at hlt'
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt' (hdeg x))
