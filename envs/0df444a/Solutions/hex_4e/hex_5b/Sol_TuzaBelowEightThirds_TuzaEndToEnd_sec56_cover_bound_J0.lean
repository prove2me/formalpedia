-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_cover_bound_J0
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.025496+00:00
-- url     : https://prove2.me/submissions/cd25c7cd-2dec-415f-a6cc-18db3c5e3c06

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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_fd.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_replacement_criterion_P
import Theorems.hex_73.hex_30.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_blueEdgesP_add_Q
import Theorems.hex_5d.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_isNClique_freePageSubgraph_iff

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + lt.Q.card ≤
      3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card + tau (reducedFreePageGraph lt) := by
  obtain ⟨E0, hE0_cov, hE0_card⟩ := exists_min_cover (reducedFreePageGraph lt)
  let E_cov : Finset (Sym2 V) := packEdges lt.A ∪ blueEdgesP lt ∪ sec56_L_sides lt ∪ E0
  have hcov : IsTriangleCover G E_cov := by
    intro T hTG hdisj
    have hdisj_A : Disjoint (triEdges T) (packEdges lt.A) :=
      hdisj.mono_right (by intro e he; simp [E_cov, he])
    have hdisj_blueP : Disjoint (triEdges T) (blueEdgesP lt) :=
      hdisj.mono_right (by intro e he; simp [E_cov, he])
    have hdisj_L : Disjoint (triEdges T) (sec56_L_sides lt) :=
      hdisj.mono_right (by intro e he; simp [E_cov, he])
    have hdisj_E0 : Disjoint (triEdges T) E0 :=
      hdisj.mono_right (by intro e he; simp [E_cov, he])
    have hTH : lt.H.IsNClique 3 T := isNClique_deleteEdges_iff.mpr ⟨hTG, hdisj_A⟩
    have hblue_unocc : ∀ e ∈ triEdges T, e ∈ packEdges lt.O → e ∉ packEdges lt.K := by
      intro e heT heO heK
      rw [packEdges_union, Finset.mem_union] at heK
      rcases heK with heA | heP
      · exact Finset.disjoint_left.mp hdisj_A heT heA
      · exact Finset.disjoint_left.mp hdisj_blueP heT (Finset.mem_inter.mpr ⟨heP, heO⟩)
    have hred_le := lt.H_redCount_le_one hTH
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hTG.card_eq]; omega : 0 < T.card)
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
    have he_red_Q : e_red ∈ packEdges lt.Q := by
      by_contra hnotQ
      have hdisj_Q : Disjoint (triEdges T) (packEdges (lt.Q \ ∅)) := by
        rw [Finset.sdiff_empty, Finset.disjoint_left]
        intro e heT heQ
        by_cases heO : e ∈ packEdges lt.O
        · exact hblue_unocc e heT heO (packEdges_mono lt.Q_subset_K heQ)
        · have hmem : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨heT, heO⟩
          rw [sourceBaseSet_eq_singleton hred1, Finset.mem_singleton] at hmem
          change e = e_red at hmem
          exact hnotQ (hmem ▸ heQ)
      exact replacement_criterion_Q lt (Finset.empty_subset _) hTH hred1 hdisj_Q (x := fun _ => v0)
        (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)
        (fun _ h => (Finset.notMem_empty _ h).elim)
    obtain ⟨q, hqQ, he_red_q⟩ := mem_packEdges_iff.mp he_red_Q
    have hq_base : sourceBaseSet lt.O q = {e_red} := by
      have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
      have hmem : e_red ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨he_red_q, he_red_isRed⟩
      rw [sourceBaseSet_eq_singleton hqred] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
    have hFree : IsFreePage lt q T := by
      refine ⟨hqQ, hTH, ?_, ?_⟩
      · rw [hq_base]; exact Finset.singleton_subset_iff.mpr he_red_T
      · intro e he
        rw [Finset.mem_sdiff, hq_base, Finset.mem_singleton] at he
        have heO : e ∈ packEdges lt.O := by
          by_contra hnotO
          have hmem : e ∈ sourceBaseSet lt.O T := Finset.mem_sdiff.mpr ⟨he.1, hnotO⟩
          rw [sourceBaseSet_eq_singleton hred1, Finset.mem_singleton] at hmem
          exact he.2 hmem
        exact Finset.mem_sdiff.mpr ⟨heO, hblue_unocc e he.1 heO⟩
    have hTJ : (freePageSubgraph lt).IsNClique 3 T :=
      (sec56_isNClique_freePageSubgraph_iff lt).mpr ⟨q, hqQ, hFree⟩
    have hTJ0 : (reducedFreePageGraph lt).IsNClique 3 T :=
      isNClique_deleteEdges_iff.mpr ⟨hTJ, hdisj_L⟩
    exact hE0_cov T hTJ0 hdisj_E0
  have hLsides_le : (sec56_L_sides lt).card ≤ 2 * (Q_L lt).card := by
    calc
      (sec56_L_sides lt).card ≤ ∑ q ∈ Q_L lt, (singleSides lt q).card := Finset.card_biUnion_le
      _ = ∑ _q ∈ Q_L lt, 2 := Finset.sum_congr rfl (fun q hq =>
          card_singleSides (Q_L_subset_singleSources lt hq))
      _ = 2 * (Q_L lt).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEcov_le : E_cov.card ≤
      (packEdges lt.A).card + (blueEdgesP lt).card + (sec56_L_sides lt).card + E0.card := by
    calc
      E_cov.card ≤ (packEdges lt.A ∪ blueEdgesP lt ∪ sec56_L_sides lt).card + E0.card :=
        Finset.card_union_le _ _
      _ ≤ (packEdges lt.A ∪ blueEdgesP lt).card + (sec56_L_sides lt).card + E0.card := by
        have := Finset.card_union_le (packEdges lt.A ∪ blueEdgesP lt) (sec56_L_sides lt); omega
      _ ≤ (packEdges lt.A).card + (blueEdgesP lt).card + (sec56_L_sides lt).card + E0.card := by
        have := Finset.card_union_le (packEdges lt.A) (blueEdgesP lt); omega
  have htau := tau_le_card hcov
  have hA := card_packEdges_of_packing lt.valid.A_pack
  have hP := card_blueEdgesP_add_Q lt
  omega
