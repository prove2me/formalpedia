-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_witness
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:44:18.113551+00:00
-- url     : https://prove2.me/submissions/89981e9f-95f6-443c-a54c-0468334ae748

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
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_ec.hex_c6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_singlePage_unique
import Theorems.hex_5d.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_isNClique_freePageSubgraph_iff
import Theorems.hex_16.hex_59.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_paired_single_occ_ge
import Theorems.hex_4e.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_cover_bound_J0
import Theorems.hex_aa.hex_1e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound
import Theorems.hex_b6.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_marked_packing_lemma_triMarks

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


 theorem sec56_reducedFreePageGraph_le_H [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : reducedFreePageGraph lt ≤ lt.H :=
  (sec56_reducedFreePageGraph_le_J lt).trans (sec56_freePageSubgraph_le_H lt)


/-- Every triangle of `reducedFreePageGraph lt` is edge-disjoint from `L_pages lt`. -/
 theorem sec56_reduced_tri_disjoint_L_pages [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : (reducedFreePageGraph lt).IsNClique 3 T) :
    Disjoint (triEdges T) (packEdges (L_pages lt)) := by
  obtain ⟨hTJ, hdisj_L⟩ := isNClique_deleteEdges_iff.mp hT
  obtain ⟨q, hqQ, hF⟩ := (sec56_isNClique_freePageSubgraph_iff lt).mp hTJ
  have hq_not_QL : q ∉ Q_L lt := by
    intro hqL
    have hqS := Q_L_subset_singleSources lt hqL
    have hTeq : T = singlePage lt q := singlePage_unique hqS hF
    obtain ⟨e, he⟩ := Finset.card_pos.mp
      (by rw [card_singleSides hqS]; omega : 0 < (singleSides lt q).card)
    exact Finset.disjoint_left.mp hdisj_L
      (hTeq.symm ▸ (Finset.mem_sdiff.mp he).1)
      (Finset.mem_biUnion.mpr ⟨q, hqL, he⟩)
  rw [Finset.disjoint_left]
  intro e heT heL
  obtain ⟨F', hF'L, heF'⟩ := mem_packEdges_iff.mp heL
  obtain ⟨q', hq'L, rfl⟩ := Finset.mem_image.mp hF'L
  have hq'S := Q_L_subset_singleSources lt hq'L
  rw [← singleSides_union_base hq'S, Finset.mem_union] at heF'
  rcases heF' with heSide | heBase
  · exact Finset.disjoint_left.mp hdisj_L heT (Finset.mem_biUnion.mpr ⟨q', hq'L, heSide⟩)
  · have heRed : isRed lt.O e := (Finset.mem_sdiff.mp heBase).2
    have heT_base : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨heT, heRed⟩
    rw [hF.sourceBaseSet_eq] at heT_base
    have hEq : q = q' := owner_eq_of_mem_triEdges lt.Q_pack_G hqQ (Q_L_subset_Q lt hq'L)
      (sourceBaseSet_subset_triEdges lt.O q heT_base)
      (sourceBaseSet_subset_triEdges lt.O q' heBase)
    exact hq_not_QL (hEq ▸ hq'L)


end FreePageGraph

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V)) :
    let c : Tuza.Counts := {
      k := lt.O.card
      tau := tau G
      a := lt.A.card
      p := lt.Q.card
      m := lt.P.card
      u := (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card
      v := (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card
      j := (H_L lt).card
    }
    ∃ F : Finset (Finset V),
      IsTrianglePacking G F ∧
      (∀ T ∈ F, ∃ q ∈ lt.Q, IsFreePage lt q T) ∧
      F.card = (Q_L lt).card + nu (reducedFreePageGraph lt) ∧
      (F.card : ℤ) ≤ c.d + 9 * c.eta - c.a + c.u + 2 * (c.m - c.p) + c.t ∧
      (F.card : ℤ) ≤ c.u + 2 * c.j + 2 * c.B - 5 * c.eta ∧
      tau G + lt.Q.card ≤
        3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card + tau (reducedFreePageGraph lt) := by
  classical
  intro c
  obtain ⟨F0, hF0_pack, hF0_card⟩ := exists_max_packing (reducedFreePageGraph lt)
  have hF0_H : IsTrianglePacking lt.H F0 := hF0_pack.mono (sec56_reducedFreePageGraph_le_H lt)
  have hdisj_LF0_edges : Disjoint (packEdges (L_pages lt)) (packEdges F0) := by
    rw [Finset.disjoint_right]
    intro e heF0 heL
    obtain ⟨T, hTF0, heT⟩ := mem_packEdges_iff.mp heF0
    exact Finset.disjoint_left.mp (sec56_reduced_tri_disjoint_L_pages lt (hF0_pack.1 T hTF0)) heT heL
  let F : Finset (Finset V) := L_pages lt ∪ F0
  have hF_pack_H : IsTrianglePacking lt.H F := (L_pages_packing lt).union hF0_H hdisj_LF0_edges
  have hF_pack_G : IsTrianglePacking G F := (isTrianglePacking_deleteEdges_iff.mp hF_pack_H).1
  have hdisj_LF0 : Disjoint (L_pages lt) F0 :=
    (L_pages_packing lt).disjoint_of_disjoint_packEdges hdisj_LF0_edges
  have hF_card : F.card = (Q_L lt).card + nu (reducedFreePageGraph lt) := by
    rw [Finset.card_union_of_disjoint hdisj_LF0, card_L_pages lt, hF0_card]
  have hF_free : ∀ T ∈ F, ∃ q ∈ lt.Q, IsFreePage lt q T := by
    intro T hT
    rw [Finset.mem_union] at hT
    rcases hT with hTL | hTF0
    · obtain ⟨q, hqL, rfl⟩ := Finset.mem_image.mp hTL
      exact ⟨q, Q_L_subset_Q lt hqL, singlePage_isFreePage (Q_L_subset_singleSources lt hqL)⟩
    · exact (sec56_isNClique_freePageSubgraph_iff lt).mp
        ((hF0_pack.1 T hTF0).mono (sec56_reducedFreePageGraph_le_J lt))
  let srcOf : Finset V → Finset V := fun T =>
    if h : T ∈ F then Classical.choose (hF_free T h) else ∅
  have hsrcOf : ∀ T (hT : T ∈ F), srcOf T ∈ lt.Q ∧ IsFreePage lt (srcOf T) T := by
    intro T hT
    simpa only [srcOf, hT, ↓reduceDIte] using Classical.choose_spec (hF_free T hT)
  let Q_repl : Finset (Finset V) := F.image srcOf
  let Q_F : Finset (Finset V) := (lt.Q \ Q_repl) ∪ F
  have hQ_F_pack : IsTrianglePacking lt.H Q_F := by
    have h1 : IsTrianglePacking lt.H (lt.Q \ Q_repl) := lt.Q_pack_H.subset Finset.sdiff_subset
    refine h1.union hF_pack_H ?_
    rw [Finset.disjoint_right]
    intro e heF heRest
    obtain ⟨T, hTF, heT⟩ := mem_packEdges_iff.mp heF
    exact Finset.disjoint_left.mp
      ((hsrcOf T hTF).2.disjoint_packEdges_sdiff lt.Q_subset_K
        (Finset.mem_image_of_mem srcOf hTF)) heT heRest
  have hQ_F_red : ∀ T ∈ Q_F, redCount lt.O T = 1 := by
    intro T hT
    rw [Finset.mem_union] at hT
    rcases hT with h1 | h2
    · exact (mem_Q_iff.mp (Finset.mem_sdiff.mp h1).1).2
    · exact (hsrcOf T h2).2.redCount_eq_one
  have hreg_QF : tau G + lt.A.card + (touchedPairedRoots lt.O lt.A Q_F).card ≤ 3 * lt.O.card :=
    regional_bound lt.valid.O_pack lt.O_card_eq_nu lt.valid.A_pack lt.valid.A_one_blue
      hQ_F_pack hQ_F_red
  let C1P := (pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)
  let C1P_hit := C1P.filter (fun R => ¬ Disjoint (triEdges R) (packEdges F))
  let C1P_surv := C1P.filter (fun R => Disjoint (triEdges R) (packEdges F))
  have hC1P_split : C1P_surv.card + C1P_hit.card = C1P.card :=
    Finset.card_filter_add_card_filter_not (s := C1P)
      (p := fun R => Disjoint (triEdges R) (packEdges F))
  have hhit_sub : C1P_hit ⊆ touchedPairedRoots lt.O lt.A Q_F := by
    intro R hR
    have hRC1 : R ∈ C1P := (Finset.mem_filter.mp hR).1
    have hRp : R ∈ pairedRoots lt.O lt.A := (Finset.mem_filter.mp hRC1).1
    have hnd : ¬ Disjoint (triEdges R) (packEdges F) := (Finset.mem_filter.mp hR).2
    obtain ⟨e, heR, heF⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨T, hTF, heT⟩ := mem_packEdges_iff.mp heF
    exact mem_touchedPairedRoots_iff.mpr
      ⟨hRp, T, Finset.mem_union_right _ hTF, Finset.not_disjoint_iff.mpr ⟨e, heT, heR⟩⟩
  have hswitched : c.tau + c.a + (C1P_hit.card : ℤ) ≤ 3 * c.k := by
    have hle := Finset.card_le_card hhit_sub
    dsimp only [c]
    omega
  -- Second marking: `M2 = F ∪ C1P_surv` on `lt.K` with `U = ∅`.
  have hdisj_F_surv_edges : Disjoint (packEdges F) (packEdges C1P_surv) := by
    rw [Finset.disjoint_right]
    intro e heS heF
    obtain ⟨R, hRS, heR⟩ := mem_packEdges_iff.mp heS
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hRS).2 heR heF
  have hsurv_pack_G : IsTrianglePacking G C1P_surv :=
    lt.valid.O_pack.subset
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        (pairedRoots_subset lt.O lt.A)))
  let M2 : Finset (Finset V) := F ∪ C1P_surv
  have hM2_pack : IsTrianglePacking G M2 := hF_pack_G.union hsurv_pack_G hdisj_F_surv_edges
  have hdisj_F_surv : Disjoint F C1P_surv :=
    hF_pack_G.disjoint_of_disjoint_packEdges hdisj_F_surv_edges
  have hM2_inter : ∀ σ ∈ M2, (triEdges σ ∩ packEdges lt.K).card = 1 := by
    intro σ hσ
    rw [Finset.mem_union] at hσ
    rcases hσ with hF_mem | hS_mem
    · have ⟨hqQ, hFree⟩ := hsrcOf σ hF_mem
      rw [hFree.inter_packEdges_K]
      exact card_sourceBaseSet (mem_Q_iff.mp hqQ).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hS_mem).1).2
  have hmark2 : tau G + 9 * lt.K.card + M2.card ≤ 12 * nu G :=
    marked_packing_lemma_triMarks G lt.K M2 lt.K_pack hM2_pack hM2_inter
  have hK_card : lt.K.card = lt.A.card + lt.P.card := Finset.card_union_of_disjoint lt.disjoint_A_P
  have hM2_card : M2.card = F.card + C1P_surv.card := Finset.card_union_of_disjoint hdisj_F_surv
  have hmarked_int :
      c.tau + 9 * (c.a + c.m) + (F.card : ℤ) + (C1P.card : ℤ) - (C1P_hit.card : ℤ) ≤ 12 * c.k := by
    have hnu : nu G = lt.O.card := lt.O_card_eq_nu.symm
    rw [hK_card, hM2_card, hnu] at hmark2
    dsimp only [c]
    omega
  have hpaired : c.a - c.u - 2 * (c.m - c.p) ≤ (C1P.card : ℤ) :=
    sec56_paired_single_occ_ge lt
  have hfp := Tuza.Counts.free_packing c (F.card : ℤ) (C1P.card : ℤ) (C1P_hit.card : ℤ)
    hpaired hswitched hmarked_int
  exact ⟨F, hF_pack_G, hF_free, hF_card, hfp.1, hfp.2, sec56_cover_bound_J0 lt⟩
