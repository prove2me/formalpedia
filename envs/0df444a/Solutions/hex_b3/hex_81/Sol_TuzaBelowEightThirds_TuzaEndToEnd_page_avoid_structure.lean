-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.page_avoid_structure
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:00.824475+00:00
-- url     : https://prove2.me/submissions/0ebe1b46-df63-4850-8a4d-91452fe011dc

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
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V}
    (hJG : G.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt)) :
    let Q_J := lt.P.filter (fun T => ¬ Disjoint (triEdges J) (triEdges T))
    lt.H.IsNClique 3 J ∧
    Q_J ⊆ pageAvailSources lt ∧
    Disjoint (triEdges J) (packEdges (lt.P \ Q_J)) ∧
    (∀ q ∈ Q_J, Nonempty (GateData lt J q)) ∧
    Q_J.card ≤ 3 := by
  intro Q_J
  have hE0_sub : E0_page lt ⊆ E_page lt := fun e he => by
    unfold E_page; exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have hKsdiff_sub : packEdges lt.K \ omittedGates lt ⊆ E_page lt := fun e he =>
    hE0_sub (Finset.mem_union_left _ he)
  have hA_sub : packEdges lt.A ⊆ E_page lt := by
    intro e heA
    apply hKsdiff_sub
    refine Finset.mem_sdiff.mpr ⟨packEdges_mono lt.A_subset_K heA, ?_⟩
    intro heOm
    obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp heOm
    have hqP : q ∈ lt.P :=
      lt.Q_subset_P (Finset.union_subset (Q_L_subset_Q lt) (repeatedSources_subset_Q lt) hq)
    exact Finset.disjoint_left.mp lt.disjoint_packEdges_P_A
      (mem_packEdges_iff.mpr ⟨q, hqP, sourceGates_subset_triEdges lt.O q heq⟩) heA
  have hTH : lt.H.IsNClique 3 J :=
    isNClique_deleteEdges_iff.mpr ⟨hJG, hdisj.mono_right hA_sub⟩
  -- Every edge of J meeting packEdges lt.P must be a gate of a unique q ∈ pageAvailSources lt
  have hedge_avail : ∀ e ∈ triEdges J, ∀ T ∈ lt.P, e ∈ triEdges T →
      T ∈ pageAvailSources lt ∧ e ∈ sourceGates lt.O T := by
    intro e heJ T hTP heT
    have heK : e ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨T, lt.P_subset_K hTP, heT⟩
    have heOm : e ∈ omittedGates lt := by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj heJ (hKsdiff_sub (Finset.mem_sdiff.mpr ⟨heK, hnot⟩))
    obtain ⟨q, hqOm, heq_gate⟩ := Finset.mem_biUnion.mp heOm
    have hqQ : q ∈ lt.Q :=
      Finset.union_subset (Q_L_subset_Q lt) (repeatedSources_subset_Q lt) hqOm
    have hEq : T = q := owner_eq_of_mem_triEdges lt.P_pack_G hTP (lt.Q_subset_P hqQ) heT
      (sourceGates_subset_triEdges lt.O q heq_gate)
    subst hEq
    refine ⟨?_, heq_gate⟩
    rw [omittedSources, Finset.mem_union] at hqOm
    rcases hqOm with hQL | hRep
    · exact Finset.mem_union_left _ hQL
    · apply Finset.mem_union_right
      refine Finset.mem_sdiff.mpr ⟨hRep, ?_⟩
      intro hBad
      rw [Finset.mem_union] at hBad
      rcases hBad with hQ0 | hQrep
      · have hin : e ∈ E_page lt := by
          unfold E_page
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨T, hQ0, heq_gate⟩))
        exact Finset.disjoint_left.mp hdisj heJ hin
      · have hin : e ∈ E_page lt := by
          unfold E_page
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T, hQrep, heq_gate⟩)
        exact Finset.disjoint_left.mp hdisj heJ hin
  have hQJ_sub : Q_J ⊆ pageAvailSources lt := by
    intro T hT
    rw [Finset.mem_filter, Finset.not_disjoint_iff] at hT
    obtain ⟨e, heJ, heT⟩ := hT.2
    exact (hedge_avail e heJ T hT.1 heT).1
  have hJ_disj_rest : Disjoint (triEdges J) (packEdges (lt.P \ Q_J)) := by
    rw [Finset.disjoint_left]
    intro e heJ heR
    obtain ⟨T, hTR, heT⟩ := mem_packEdges_iff.mp heR
    rw [Finset.mem_sdiff] at hTR
    exact hTR.2 (Finset.mem_filter.mpr ⟨hTR.1, fun hd => Finset.disjoint_left.mp hd heJ heT⟩)
  have hgate_data : ∀ q ∈ Q_J, Nonempty (GateData lt J q) := by
    intro q hq
    have hqP : q ∈ lt.P := (Finset.mem_filter.mp hq).1
    have hqQ : q ∈ lt.Q := pageAvailSources_subset_Q lt (hQJ_sub hq)
    have hnd := (Finset.mem_filter.mp hq).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heJ, heq⟩ := hnd
    have heGate := (hedge_avail e heJ q hqP heq).2
    obtain ⟨a, b, z, hab, haz, hbz, rfl, hq_eq, _, hbase, hgates, hverts, hapex, _, _, _⟩ :=
      source_destruct_of_gate (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2 heGate
    have hbase_not_J : s(a, b) ∉ triEdges J := by
      intro hmem
      have hab_q : s(a, b) ∈ triEdges q :=
        sourceBaseSet_subset_triEdges lt.O q (by rw [hbase]; simp)
      have hab_gate := (hedge_avail s(a, b) hmem q hqP hab_q).2
      exact Finset.disjoint_left.mp (disjoint_sourceBaseSet_sourceGates lt.O q)
        (by rw [hbase]; simp) hab_gate
    have hb_not_J : b ∉ J := source_other_base_notMem_of_gate_mem (z := z) hab heJ hbase_not_J
    exact ⟨⟨a, b, z, hab, haz, hbz, hq_eq, hbase, hgates, hverts, hapex, heJ, hb_not_J⟩⟩
  have hQJ_le3 : Q_J.card ≤ 3 := by
    obtain ⟨e0, _⟩ := triEdges_nonempty_of_card_three hJG.card_eq
    classical
    let f : Finset V → Sym2 V := fun q =>
      if hq : q ∈ Q_J then
        let d := Classical.choice (hgate_data q hq)
        s(d.a, d.z)
      else e0
    have hf_maps : Set.MapsTo f (Q_J : Set (Finset V)) (triEdges J : Set (Sym2 V)) := by
      intro q hq
      have hq' : q ∈ Q_J := Finset.mem_coe.mp hq
      rw [Finset.mem_coe]
      simp only [f, hq', ↓reduceDIte]
      exact (Classical.choice (hgate_data q hq')).hgate_J
    have hf_inj : Set.InjOn f (Q_J : Set (Finset V)) := by
      intro q₁ h1 q₂ h2 hEq
      have h1' : q₁ ∈ Q_J := Finset.mem_coe.mp h1
      have h2' : q₂ ∈ Q_J := Finset.mem_coe.mp h2
      simp only [f, h1', h2', ↓reduceDIte] at hEq
      let d₁ := Classical.choice (hgate_data q₁ h1')
      let d₂ := Classical.choice (hgate_data q₂ h2')
      have hm1 : s(d₁.a, d₁.z) ∈ triEdges q₁ :=
        sourceGates_subset_triEdges lt.O q₁ (by rw [d₁.hgates]; simp)
      have hm2 : s(d₂.a, d₂.z) ∈ triEdges q₂ :=
        sourceGates_subset_triEdges lt.O q₂ (by rw [d₂.hgates]; simp)
      exact owner_eq_of_mem_triEdges lt.P_pack_G
        (Finset.mem_filter.mp h1').1 (Finset.mem_filter.mp h2').1 hm1 (hEq ▸ hm2)
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rwa [card_triEdges_of_card_three hJG.card_eq] at hle
  exact ⟨hTH, hQJ_sub, hJ_disj_rest, hgate_data, hQJ_le3⟩
