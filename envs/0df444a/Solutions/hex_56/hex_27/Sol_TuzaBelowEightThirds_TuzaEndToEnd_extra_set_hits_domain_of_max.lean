-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.extra_set_hits_domain_of_max
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.012574+00:00
-- url     : https://prove2.me/submissions/21860c18-24a4-4b1c-a382-f3157bdd90e4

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
    {i0 : ι} (hi0 : i0 ∈ I)
    {X : Finset (Sym2 V)} {P0 : Finset (Finset V)}
    (hP0_pack : IsTrianglePacking G P0)
    (hP0_card : (D i0).quota < P0.card)
    (hP0_edges : packEdges P0 ⊆ (D i0).edges ∪ X) :
    ∃ j ∈ I, j ≠ i0 ∧ ∀ P ∈ (D j).options, ¬ Disjoint X (packEdges P) := by
  classical
  by_contra hall
  push Not at hall
  let I' := I.erase i0
  let choice : ι → Finset (Finset V) := fun j =>
    if hj : j ∈ I' then
      Classical.choose (hall j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    else ∅
  have hchoice : ∀ j ∈ I', choice j ∈ (D j).options ∧ Disjoint X (packEdges (choice j)) := by
    intro j hj
    simpa only [choice, hj, ↓reduceDIte] using
      Classical.choose_spec (hall j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hvalid : ∀ j ∈ I', IsTrianglePacking G (choice j) ∧
      (choice j).card = (D j).quota ∧ packEdges (choice j) ⊆ (D j).edges :=
    fun j hj => (D j).options_valid (choice j) (hchoice j hj).1
  have hpw_edges : ∀ j₁ ∈ I', ∀ j₂ ∈ I', j₁ ≠ j₂ →
      Disjoint (packEdges (choice j₁)) (packEdges (choice j₂)) := fun j₁ h1 j₂ h2 hne =>
    (hdisj (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2) hne).mono
      (hvalid j₁ h1).2.2 (hvalid j₂ h2).2.2
  have hpw_sets : Set.PairwiseDisjoint (I' : Set ι) choice := fun j₁ h1 j₂ h2 hne =>
    (hvalid j₁ h1).1.disjoint_of_disjoint_packEdges (hpw_edges j₁ h1 j₂ h2 hne)
  let Prest := I'.biUnion choice
  have hPrest_pack : IsTrianglePacking G Prest := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨j, hj, hSj⟩ := Finset.mem_biUnion.mp hS
      exact (hvalid j hj).1.1 S hSj
    · intro S₁ h1 S₂ h2 hne
      obtain ⟨j₁, hj1, hS1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h1)
      obtain ⟨j₂, hj2, hS2⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h2)
      by_cases hj : j₁ = j₂
      · subst hj
        exact (hvalid j₁ hj1).1.2 hS1 hS2 hne
      · exact Finset.disjoint_left.mpr fun e he1 he2 =>
          Finset.disjoint_left.mp (hpw_edges j₁ hj1 j₂ hj2 hj)
            (mem_packEdges_iff.mpr ⟨S₁, hS1, he1⟩)
            (mem_packEdges_iff.mpr ⟨S₂, hS2, he2⟩)
  have hdisj_P0_Prest : Disjoint (packEdges P0) (packEdges Prest) := by
    rw [Finset.disjoint_left]
    intro e he0 herest
    obtain ⟨S, hSP, heS⟩ := mem_packEdges_iff.mp herest
    obtain ⟨j, hj, hSj⟩ := Finset.mem_biUnion.mp hSP
    have hej : e ∈ packEdges (choice j) := mem_packEdges_iff.mpr ⟨S, hSj, heS⟩
    have heU := hP0_edges he0
    rw [Finset.mem_union] at heU
    rcases heU with hei0 | heX
    · exact Finset.disjoint_left.mp
        (hdisj hi0 (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
        hei0 ((hvalid j hj).2.2 hej)
    · exact Finset.disjoint_left.mp (hchoice j hj).2 heX hej
  have hU_pack : IsTrianglePacking G (P0 ∪ Prest) :=
    hP0_pack.union hPrest_pack hdisj_P0_Prest
  have hdisj_sets : Disjoint P0 Prest :=
    hP0_pack.disjoint_of_disjoint_packEdges hdisj_P0_Prest
  have hPrest_card : Prest.card = ∑ j ∈ I', (D j).quota := by
    rw [Finset.card_biUnion hpw_sets]
    exact Finset.sum_congr rfl (fun j hj => (hvalid j hj).2.1)
  have hsum_eq : (D i0).quota + ∑ j ∈ I', (D j).quota = ∑ i ∈ I, (D i).quota :=
    Finset.add_sum_erase I (fun i => (D i).quota) hi0
  have hle := hmax (P0 ∪ Prest) hU_pack
  rw [Finset.card_union_of_disjoint hdisj_sets, hPrest_card] at hle
  omega
