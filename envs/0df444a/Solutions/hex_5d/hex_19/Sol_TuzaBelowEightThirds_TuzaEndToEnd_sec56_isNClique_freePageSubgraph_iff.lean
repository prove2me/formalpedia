-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_isNClique_freePageSubgraph_iff
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:10.482287+00:00
-- url     : https://prove2.me/submissions/229c8486-7abb-49f2-b9b0-03a9e69bcefd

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_fd.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_replacement_criterion_P

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgesAndOccupancy

variable {V : Type*} [DecidableEq V]


end BridgesAndOccupancy


section SimultaneousSwitching

variable {V : Type*} [Fintype V] [DecidableEq V]


end SimultaneousSwitching


section FreePageGraph

variable {V : Type*} [DecidableEq V]


 theorem sec56_freePageSubgraph_le_H {G : SimpleGraph V} (lt : LexTriple G) :
    freePageSubgraph lt ≤ lt.H := by
  intro u v huv
  rw [freePageSubgraph, SimpleGraph.fromEdgeSet_adj] at huv
  have hmem : s(u, v) ∈ sec56_freePageEdges lt := Finset.mem_coe.mp huv.1
  rw [sec56_freePageEdges, Finset.mem_union] at hmem
  rcases hmem with hblue | hbase
  · rw [Finset.mem_sdiff] at hblue
    obtain ⟨R, hRO, heR⟩ := mem_packEdges_iff.mp hblue.1
    have hadjG : G.Adj u v := triEdges_subset_edgeSet_of_isNClique (lt.valid.O_pack.1 R hRO) heR
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hadjG, fun heA => hblue.2 (packEdges_mono lt.A_subset_K (Finset.mem_coe.mp heA))⟩
  · obtain ⟨q, hqQ, heq⟩ := Finset.mem_biUnion.mp hbase
    exact triEdges_subset_edgeSet_of_isNClique (lt.Q_pack_H.1 q hqQ)
      (sourceBaseSet_subset_triEdges lt.O q heq)


end FreePageGraph

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} :
    (freePageSubgraph lt).IsNClique 3 T ↔ ∃ q ∈ lt.Q, IsFreePage lt q T := by
  constructor
  · intro hTJ
    have hTH : lt.H.IsNClique 3 T := hTJ.mono (sec56_freePageSubgraph_le_H lt)
    have hTE_sub : triEdges T ⊆ sec56_freePageEdges lt := by
      intro e heT
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges_iff.mp heT
      have hadj := hTJ.isClique hu hv huv
      rw [freePageSubgraph, SimpleGraph.fromEdgeSet_adj] at hadj
      exact Finset.mem_coe.mp hadj.1
    have hblue_unocc : ∀ e ∈ triEdges T, e ∈ packEdges lt.O → e ∉ packEdges lt.K := by
      intro e heT heO
      have hm := hTE_sub heT
      rw [sec56_freePageEdges, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2
      · obtain ⟨q, _, heq⟩ := Finset.mem_biUnion.mp h2
        exact ((Finset.mem_sdiff.mp heq).2 heO).elim
    have hred_le := lt.H_redCount_le_one hTH
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hTH.card_eq]; omega : 0 < T.card)
    have hred1 : redCount lt.O T = 1 := by
      by_contra hne1
      have hred0 : redCount lt.O T = 0 := by omega
      have hT_blue : triEdges T ⊆ packEdges lt.O := redCount_eq_zero_iff.mp hred0
      have hdisj_P : Disjoint (triEdges T) (packEdges (lt.P \ ∅)) := by
        rw [Finset.sdiff_empty, Finset.disjoint_left]
        intro e heT heP
        exact hblue_unocc e heT (hT_blue heT) (packEdges_mono lt.P_subset_K heP)
      exact replacement_criterion_P lt (Finset.empty_subset _) hTH hdisj_P (x := fun _ => v0)
        (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)
        (fun _ h => (Finset.notMem_empty _ h).elim)
    let e_red := sourceBase lt.O T hred1
    have he_red_T : e_red ∈ triEdges T := sourceBase_mem_triEdges hred1
    have he_red_isRed : isRed lt.O e_red := sourceBase_isRed hred1
    have he_red_bases : e_red ∈ allSelectedBases lt := by
      have hm := hTE_sub he_red_T
      rw [sec56_freePageEdges, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact (he_red_isRed (Finset.mem_sdiff.mp h1).1).elim
      · exact h2
    obtain ⟨q, hqQ, he_red_q⟩ := Finset.mem_biUnion.mp he_red_bases
    have hq_base : sourceBaseSet lt.O q = {e_red} := by
      have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
      rw [sourceBaseSet_eq_singleton hqred] at he_red_q ⊢
      rw [Finset.mem_singleton.mp he_red_q]
    refine ⟨q, hqQ, hqQ, hTH, ?_, ?_⟩
    · rw [hq_base]; exact Finset.singleton_subset_iff.mpr he_red_T
    · intro e he
      rw [Finset.mem_sdiff, hq_base, Finset.mem_singleton] at he
      have heO : e ∈ packEdges lt.O := by
        by_contra hnotO
        have hmem : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨he.1, hnotO⟩
        rw [sourceBaseSet_eq_singleton hred1, Finset.mem_singleton] at hmem
        exact he.2 hmem
      exact Finset.mem_sdiff.mpr ⟨heO, hblue_unocc e he.1 heO⟩
  · rintro ⟨q, hqQ, hF⟩
    refine ⟨fun u hu v hv huv => ?_, hF.2.1.card_eq⟩
    rw [freePageSubgraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨Finset.mem_coe.mpr ?_, huv⟩
    have heF : s(u, v) ∈ triEdges T := mem_triEdges_mk_iff.mpr ⟨hu, hv, huv⟩
    by_cases hbase : s(u, v) ∈ sourceBaseSet lt.O q
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqQ, hbase⟩)
    · exact Finset.mem_union_left _ (hF.2.2.2 (Finset.mem_sdiff.mpr ⟨heF, hbase⟩))
