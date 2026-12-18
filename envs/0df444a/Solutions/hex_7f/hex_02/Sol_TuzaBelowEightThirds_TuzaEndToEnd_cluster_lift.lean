-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.cluster_lift
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:02.590485+00:00
-- url     : https://prove2.me/submissions/7b51c468-8af3-4512-b1c8-8376bca31319

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Theorems.hex_de.hex_49.Thm_TuzaBelowEightThirds_TuzaEndToEnd_one_le_nu_compGraph
import Theorems.hex_dd.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_nu_eq_sum_compGraph

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


theorem isNClique_compGraph_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : (triInterGraph G).ConnectedComponent} {T : Finset V} :
    (compGraph G C).IsNClique 3 T ↔ T ∈ compTris G C := by
  constructor
  · intro hTc
    have hTG : G.IsNClique 3 T := hTc.mono (compGraph_le G C)
    obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three hTc.card_eq
    have heC : e ∈ compEdges G C := by
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp heT
      have hadj := hTc.isClique hu hv huv
      rw [compGraph, SimpleGraph.fromEdgeSet_adj] at hadj
      exact Finset.mem_coe.mp hadj.1
    obtain ⟨T', hT'C, heT'⟩ := mem_packEdges_iff.mp heC
    obtain ⟨hT'G, hmk'⟩ := mem_compTris_iff.mp hT'C
    refine mem_compTris_iff.mpr ⟨hTG, ?_⟩
    rw [← hmk']
    apply SimpleGraph.ConnectedComponent.eq.mpr
    by_cases hEq : (⟨T, hTG⟩ : { S : Finset V // G.IsNClique 3 S }) = ⟨T', hT'G⟩
    · rw [hEq]
    · exact SimpleGraph.Adj.reachable ⟨hEq, fun hdisj =>
        Finset.disjoint_left.mp hdisj heT heT'⟩
  · intro hTC
    obtain ⟨hTG, _⟩ := mem_compTris_iff.mp hTC
    refine ⟨fun u hu v hv huv => ?_, hTG.card_eq⟩
    rw [compGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨Finset.mem_coe.mpr (mem_packEdges_iff.mpr
      ⟨T, hTC, mem_triEdges_mk_iff.mpr ⟨hu, hv, huv⟩⟩), huv⟩

theorem disjoint_compEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : (triInterGraph G).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compEdges G C₁) (compEdges G C₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨T₁, hT₁, heT₁⟩ := mem_packEdges_iff.mp he1
  obtain ⟨T₂, hT₂, heT₂⟩ := mem_packEdges_iff.mp he2
  obtain ⟨h1G, hmk1⟩ := mem_compTris_iff.mp hT₁
  obtain ⟨h2G, hmk2⟩ := mem_compTris_iff.mp hT₂
  apply hne
  rw [← hmk1, ← hmk2]
  apply SimpleGraph.ConnectedComponent.eq.mpr
  by_cases hEq : (⟨T₁, h1G⟩ : { S : Finset V // G.IsNClique 3 S }) = ⟨T₂, h2G⟩
  · rw [hEq]
  · exact SimpleGraph.Adj.reachable ⟨hEq, fun hdisj =>
      Finset.disjoint_left.mp hdisj heT₁ heT₂⟩


theorem tau_eq_sum_compGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    tau G = ∑ C : (triInterGraph G).ConnectedComponent, tau (compGraph G C) := by
  apply le_antisymm
  · choose Eopt hEopt_cov hEopt_card using fun C => exists_min_cover (compGraph G C)
    have hU_cov : IsTriangleCover G (Finset.univ.biUnion Eopt) := by
      intro T hT hdisj
      let C := (triInterGraph G).connectedComponentMk ⟨T, hT⟩
      have hTc : (compGraph G C).IsNClique 3 T :=
        isNClique_compGraph_iff.mpr (mem_compTris_iff.mpr ⟨hT, rfl⟩)
      apply hEopt_cov C T hTc
      exact hdisj.mono_right (Finset.subset_biUnion_of_mem Eopt (Finset.mem_univ C))
    calc
      tau G ≤ (Finset.univ.biUnion Eopt).card := tau_le_card hU_cov
      _ ≤ ∑ C : (triInterGraph G).ConnectedComponent, (Eopt C).card := Finset.card_biUnion_le
      _ = ∑ C : (triInterGraph G).ConnectedComponent, tau (compGraph G C) := by
        simp only [hEopt_card]
  · obtain ⟨E, hEcov, hEcard⟩ := exists_min_cover G
    have hC_cov : ∀ C : (triInterGraph G).ConnectedComponent,
        IsTriangleCover (compGraph G C) (E ∩ compEdges G C) := by
      intro C T hTc hdisj
      have hTC : T ∈ compTris G C := isNClique_compGraph_iff.mp hTc
      apply hEcov T (hTc.mono (compGraph_le G C))
      rw [Finset.disjoint_left]
      intro e heT heE
      exact Finset.disjoint_left.mp hdisj heT
        (Finset.mem_inter.mpr ⟨heE, mem_packEdges_iff.mpr ⟨T, hTC, heT⟩⟩)
    have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (triInterGraph G).ConnectedComponent)
        (fun C => E ∩ compEdges G C) := fun C₁ _ C₂ _ hne =>
      (disjoint_compEdges hne).mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      ∑ C : (triInterGraph G).ConnectedComponent, tau (compGraph G C)
          ≤ ∑ C : (triInterGraph G).ConnectedComponent, (E ∩ compEdges G C).card :=
        Finset.sum_le_sum (fun C _ => tau_le_card (hC_cov C))
      _ = (Finset.univ.biUnion (fun C => E ∩ compEdges G C)).card :=
        (Finset.card_biUnion hpw).symm
      _ ≤ E.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ =>
        Finset.inter_subset_left))
      _ = tau G := hEcard


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem solution {a b c : ℕ}
    (hcomp : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      1 ≤ nu G' → a * tau G' + c ≤ b * nu G')
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    a * tau G + c * cDelta G ≤ b * nu G := by
  rw [tau_eq_sum_compGraph G, nu_eq_sum_compGraph G, cDelta]
  have hsum :
      ∑ C : (triInterGraph G).ConnectedComponent, (a * tau (compGraph G C) + c) ≤
      ∑ C : (triInterGraph G).ConnectedComponent, (b * nu (compGraph G C)) :=
    Finset.sum_le_sum (fun C _ => hcomp (compGraph G C) (one_le_nu_compGraph G C))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm _ c, ← Finset.mul_sum] at hsum
  exact hsum
