-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.boundary_after_swap
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.962297+00:00
-- url     : https://prove2.me/submissions/23d1c4d9-eba7-4c4f-8b69-7634a372c38e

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ pairedRoots lt.O lt.A)
    {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    (hpos : posOfBoundary lt.O lt.A T ∈ S) :
    (G.deleteEdges (packEdges (swapA lt.O lt.A S) : Set (Sym2 V))).IsNClique 3 T ∧
    redCount (swapO lt.O lt.A S) T = 1 := by
  obtain ⟨g, e, rho, hET, _, _, _, hg, ⟨R_u, hRu, heRu⟩, _, hrho,
    _, heNotA, _, _, _, _⟩ := hT.edges_props
  let R := posOfBoundary lt.O lt.A T
  have hRp : R ∈ pairedRoots lt.O lt.A := hS hpos
  have hA_R : outerPageOf lt.O lt.A R ∈ lt.A := outerPageOf_mem hRp
  have hg_in_AR : g ∈ triEdges (outerPageOf lt.O lt.A R) := by
    have hm := (posOfBoundary_spec lt hT).2.1
    rw [Finset.not_disjoint_iff] at hm
    obtain ⟨x, hxT, hxAR⟩ := hm
    have hxA : x ∈ packEdges lt.A := mem_packEdges_iff.mpr ⟨_, hA_R, hxAR⟩
    have hrhoNotA : rho ∉ packEdges lt.A := fun h =>
      hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · exact hxAR
    · exact (heNotA hxA).elim
    · exact (hrhoNotA hxA).elim
  have hSO : S ⊆ lt.O := hS.trans (pairedRoots_subset lt.O lt.A)
  have hswapO_sub : packEdges (swapO lt.O lt.A S) ⊆ packEdges lt.O ∪ packEdges lt.A := by
    intro x hx
    obtain ⟨X, hXO', hxX⟩ := mem_packEdges_iff.mp hx
    rw [swapO, Finset.mem_union] at hXO'
    rcases hXO' with h1 | h2
    · exact Finset.mem_union_left _ (mem_packEdges_iff.mpr ⟨X, (Finset.mem_sdiff.mp h1).1, hxX⟩)
    · obtain ⟨R', hR'S, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.mem_union_right _ (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem (hS hR'S), hxX⟩)
  have hswapA_sub : packEdges (swapA lt.O lt.A S) ⊆ packEdges lt.O ∪ packEdges lt.A := by
    intro x hx
    obtain ⟨X, hXA', hxX⟩ := mem_packEdges_iff.mp hx
    rw [swapA, Finset.mem_union] at hXA'
    rcases hXA' with h1 | h2
    · exact Finset.mem_union_right _ (mem_packEdges_iff.mpr ⟨X, (Finset.mem_sdiff.mp h1).1, hxX⟩)
    · exact Finset.mem_union_left _ (mem_packEdges_iff.mpr ⟨X, hSO h2, hxX⟩)
  have hrhoNotOA : rho ∉ packEdges lt.O ∪ packEdges lt.A := fun h =>
    hrho (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  -- 1. T avoids packEdges (swapA lt.O lt.A S).
  have hT_disj_A' : Disjoint (triEdges T) (packEdges (swapA lt.O lt.A S)) := by
    rw [hET, Finset.disjoint_left]
    intro x hx hxA'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨X, hXA', hgX⟩ := mem_packEdges_iff.mp hxA'
      rw [swapA, Finset.mem_union] at hXA'
      rcases hXA' with h1 | h2
      · rw [Finset.mem_sdiff] at h1
        have hEq := owner_eq_of_mem_triEdges lt.valid.A_pack h1.1 hA_R hgX hg_in_AR
        exact h1.2 (hEq ▸ Finset.mem_image_of_mem (outerPageOf lt.O lt.A) hpos)
      · exact (Finset.mem_sdiff.mp hg).2 (mem_packEdges_iff.mpr ⟨X, hSO h2, hgX⟩)
    · obtain ⟨X, hXA', heX⟩ := mem_packEdges_iff.mp hxA'
      rw [swapA, Finset.mem_union] at hXA'
      rcases hXA' with h1 | h2
      · exact heNotA (mem_packEdges_iff.mpr ⟨X, (Finset.mem_sdiff.mp h1).1, heX⟩)
      · have hEq := owner_eq_of_mem_triEdges lt.valid.O_pack
          (unpairedRoots_subset _ _ hRu) (hSO h2) heRu heX
        exact (Finset.mem_sdiff.mp hRu).2 (hEq ▸ hS h2)
    · exact hrhoNotOA (hswapA_sub hxA')
  -- 2. redCount (swapO lt.O lt.A S) T = 1 (with unique red edge rho).
  have hred : redCount (swapO lt.O lt.A S) T = 1 := by
    have hg_blue' : g ∈ packEdges (swapO lt.O lt.A S) :=
      mem_packEdges_iff.mpr ⟨_, Finset.mem_union_right _
        (Finset.mem_image_of_mem (outerPageOf lt.O lt.A) hpos), hg_in_AR⟩
    have he_blue' : e ∈ packEdges (swapO lt.O lt.A S) := by
      have hRu_notS : R_u ∉ S := fun h => (Finset.mem_sdiff.mp hRu).2 (hS h)
      exact mem_packEdges_iff.mpr ⟨R_u, Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨unpairedRoots_subset _ _ hRu, hRu_notS⟩), heRu⟩
    have hrho_red' : rho ∉ packEdges (swapO lt.O lt.A S) := fun h => hrhoNotOA (hswapO_sub h)
    have hEq : triEdges T \ packEdges (swapO lt.O lt.A S) = {rho} := by
      ext x
      rw [hET]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot hg_blue').elim
        · exact (hnot he_blue').elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hrho_red'⟩
    unfold redCount
    rw [hEq, Finset.card_singleton]
  exact ⟨isNClique_deleteEdges_iff.mpr ⟨hT.1, hT_disj_A'⟩, hred⟩
