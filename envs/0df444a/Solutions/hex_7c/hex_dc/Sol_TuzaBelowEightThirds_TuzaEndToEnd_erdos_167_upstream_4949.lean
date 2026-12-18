-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_4949
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:48:56.848429+00:00
-- url     : https://prove2.me/submissions/d668def2-935b-4fe7-949c-3d2ecb2b4c24

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_96.hex_3d.Def_TuzaBelowEightThirds_TuzaMain
import Theorems.hex_0b.hex_7d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_below_eight_thirds

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **Erdos Problem #167 Compatibility Statement (`FormalConjectures/ErdosProblems/167.lean`):**
if a finite simple graph `G` admits at most `k` pairwise edge-disjoint triangles,
then `G` can be made triangle-free by deleting at most `4949 * k / 1857` edges
(equivalently `<= (8/3 - 1/619) * k` edges). No `[DecidableRel G.Adj]` assumption is
required in the statement. -/
theorem erdos_167_below_eight_thirds (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), IsTrianglePacking G P → P.card ≤ k) :
    CanBeMadeTriangleFree G (4949 * k / 1857) := by
  classical
  have hnu : nu G ≤ k := by
    obtain ⟨P, hP, hcard⟩ := exists_max_packing G
    rw [← hcard]
    exact hpack P hP
  have hbound : 1857 * tau G ≤ 4949 * k := by
    have h := tuza_below_eight_thirds G
    omega
  have htau : tau G ≤ 4949 * k / 1857 := by omega
  exact canBeMadeTriangleFree_of_tau_le htau


end MainTheorems


section UpstreamFormalConjectures


/-- Exact equivalence between the upstream vertex-intersection packing predicate
`UpstreamTrianglePacking` and the edge-disjointness predicate `IsTrianglePacking`. -/
theorem upstreamTrianglePacking_iff_isTrianglePacking {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Finset V)) :
    UpstreamTrianglePacking G P ↔ IsTrianglePacking G P := by
  constructor
  · rintro ⟨hcliq, hpw⟩
    refine ⟨hcliq, fun S hS T hT hne => ?_⟩
    dsimp only
    rw [Finset.disjoint_left]
    intro e heS heT
    obtain ⟨u, huS, v, hvS, huv, rfl⟩ := mem_triEdges_iff.mp heS
    obtain ⟨huT, hvT, _⟩ := mem_triEdges_mk_iff.mp heT
    have hgt : 1 < (S ∩ T).card :=
      Finset.one_lt_card.mpr ⟨u, Finset.mem_inter.mpr ⟨huS, huT⟩,
        v, Finset.mem_inter.mpr ⟨hvS, hvT⟩, huv⟩
    have hle : (S ∩ T).card ≤ 1 := hpw hS hT hne
    omega
  · rintro ⟨hcliq, hpw⟩
    refine ⟨hcliq, fun S hS T hT hne => ?_⟩
    by_contra hgt
    have hlt : 1 < (S ∩ T).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_inter] at hu hv
    exact Finset.disjoint_left.mp (hpw hS hT hne)
      (mem_triEdges_mk_iff.mpr ⟨hu.1, hv.1, huv⟩)
      (mem_triEdges_mk_iff.mpr ⟨hu.2, hv.2, huv⟩)

/-- Exact equivalence between the upstream edge-subset deletion predicate
`UpstreamCanBeMadeTriangleFree` and `CanBeMadeTriangleFree`. -/
theorem upstreamCanBeMadeTriangleFree_iff {V : Type*}
    (G : SimpleGraph V) (m : ℕ) :
    UpstreamCanBeMadeTriangleFree G m ↔ CanBeMadeTriangleFree G m := by
  constructor
  · rintro ⟨E, _, hcard, hcf⟩
    exact ⟨E, hcard, hcf⟩
  · rintro ⟨E, hcard, hcf⟩
    classical
    let E' : Finset (Sym2 V) := E.filter (fun e => e ∈ G.edgeSet)
    refine ⟨E', ?_, (Finset.card_filter_le E _).trans hcard, ?_⟩
    · intro e he
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    · intro T hT
      have hT' := isNClique_deleteEdges_iff.mp hT
      refine hcf T (isNClique_deleteEdges_iff.mpr ⟨hT'.1, ?_⟩)
      rw [Finset.disjoint_left]
      intro e heT heE
      have heG : e ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hT'.1 heT
      exact Finset.disjoint_left.mp hT'.2 heT (Finset.mem_filter.mpr ⟨heE, heG⟩)


end UpstreamFormalConjectures


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), UpstreamTrianglePacking G P → P.card ≤ k) :
    UpstreamCanBeMadeTriangleFree G (4949 * k / 1857) := by
  rw [upstreamCanBeMadeTriangleFree_iff]
  exact erdos_167_below_eight_thirds G k (fun P hP =>
    hpack P ((upstreamTrianglePacking_iff_isTrianglePacking G P).mpr hP))
