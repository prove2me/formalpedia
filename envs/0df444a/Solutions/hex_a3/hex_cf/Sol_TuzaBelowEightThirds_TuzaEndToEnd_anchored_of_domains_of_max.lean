-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.anchored_of_domains_of_max
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.739783+00:00
-- url     : https://prove2.me/submissions/a634a06c-bf53-48f4-bbc2-fd0bf9d3f787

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (D : ι → Domain G)
    (hdisj : (I : Set ι).Pairwise (fun i j => Disjoint (D i).edges (D j).edges))
    (hmax : ∀ O', IsTrianglePacking G O' → O'.card ≤ ∑ i ∈ I, (D i).quota)
    {T : Finset V} (hT : G.IsNClique 3 T) :
    ∃ i ∈ I, ∀ P ∈ (D i).options, ¬ Disjoint (triEdges T) (packEdges P) := by
  classical
  by_contra hall
  push Not at hall
  let choice : ι → Finset (Finset V) := fun i =>
    if hi : i ∈ I then Classical.choose (hall i hi) else ∅
  have hchoice : ∀ i ∈ I, choice i ∈ (D i).options ∧ Disjoint (triEdges T) (packEdges (choice i)) := by
    intro i hi
    simpa only [choice, hi, ↓reduceDIte] using Classical.choose_spec (hall i hi)
  have hvalid : ∀ i ∈ I, IsTrianglePacking G (choice i) ∧
      (choice i).card = (D i).quota ∧ packEdges (choice i) ⊆ (D i).edges :=
    fun i hi => (D i).options_valid (choice i) (hchoice i hi).1
  have hpw_edges : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (packEdges (choice i)) (packEdges (choice j)) := fun i hi j hj hne =>
    (hdisj hi hj hne).mono (hvalid i hi).2.2 (hvalid j hj).2.2
  have hpw_sets : Set.PairwiseDisjoint (I : Set ι) choice := fun i hi j hj hne =>
    (hvalid i hi).1.disjoint_of_disjoint_packEdges (hpw_edges i hi j hj hne)
  let Pall := I.biUnion choice
  have hPall_pack : IsTrianglePacking G Pall := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨i, hi, hSi⟩ := Finset.mem_biUnion.mp hS
      exact (hvalid i hi).1.1 S hSi
    · intro S₁ h1 S₂ h2 hne
      obtain ⟨i, hi, hS1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h1)
      obtain ⟨j, hj, hS2⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h2)
      by_cases hij : i = j
      · subst hij
        exact (hvalid i hi).1.2 hS1 hS2 hne
      · exact Finset.disjoint_left.mpr fun e he1 he2 =>
          Finset.disjoint_left.mp (hpw_edges i hi j hj hij)
            (mem_packEdges_iff.mpr ⟨S₁, hS1, he1⟩)
            (mem_packEdges_iff.mpr ⟨S₂, hS2, he2⟩)
  have hT_disj : Disjoint (triEdges T) (packEdges Pall) := by
    rw [Finset.disjoint_left]
    intro e heT heP
    obtain ⟨S, hSP, heS⟩ := mem_packEdges_iff.mp heP
    obtain ⟨i, hi, hSi⟩ := Finset.mem_biUnion.mp hSP
    exact Finset.disjoint_left.mp (hchoice i hi).2 heT (mem_packEdges_iff.mpr ⟨S, hSi, heS⟩)
  have hPall_card : Pall.card = ∑ i ∈ I, (D i).quota := by
    rw [Finset.card_biUnion hpw_sets]
    exact Finset.sum_congr rfl (fun i hi => (hvalid i hi).2.1)
  have hnotmem : T ∉ Pall :=
    notMem_of_disjoint_packEdges hT.card_eq hT_disj
  have hle := hmax (insert T Pall) (hPall_pack.insert hT hT_disj)
  rw [Finset.card_insert_of_notMem hnotmem, hPall_card] at hle
  omega
