-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.each_paired_root_at_most_one_source
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.056703+00:00
-- url     : https://prove2.me/submissions/d37c48b4-390d-4a5c-a698-3e83af46c971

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hA_max : ∀ O' A', IsTrianglePacking G O' → O'.card = O.card →
      IsTrianglePacking G A' → (∀ T ∈ A', blueCount O' T = 1) → A'.card ≤ A.card)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {R q₁ q₂ : Finset V} (hR : R ∈ pairedRoots O A)
    (hq₁ : q₁ ∈ Qs) (hq₂ : q₂ ∈ Qs)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R)) :
    q₁ = q₂ := by
  by_contra hne
  have hRO : R ∈ O := pairedRoots_subset O A hR
  let A_R := outerPageOf O A R
  have hAR : A_R ∈ A := outerPageOf_mem hR
  have hARG : G.IsNClique 3 A_R := hA.1 A_R hAR
  let O' : Finset (Finset V) := insert A_R (O.erase R)
  have hAR_disj_O : Disjoint (triEdges A_R) (packEdges (O.erase R)) :=
    outerPageOf_disjoint_O_erase hO hAb hR
  have hO'_pack : IsTrianglePacking G O' :=
    (hO.subset (Finset.erase_subset R O)).insert hARG hAR_disj_O
  have hAR_not_O : A_R ∉ O.erase R :=
    notMem_of_disjoint_packEdges hARG.card_eq hAR_disj_O
  have hO'_card : O'.card = O.card := by
    have hOpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨R, hRO⟩
    rw [Finset.card_insert_of_notMem hAR_not_O, Finset.card_erase_of_mem hRO]
    omega
  have hO'_edges : packEdges O' = triEdges A_R ∪ (packEdges O \ triEdges R) := by
    rw [packEdges_insert, hO.packEdges_erase hRO]
  have hq₁G : G.IsNClique 3 q₁ := (isNClique_deleteEdges_iff.mp (hQ.1 q₁ hq₁)).1
  have hq₂G : G.IsNClique 3 q₂ := (isNClique_deleteEdges_iff.mp (hQ.1 q₂ hq₂)).1
  have hq₁A : Disjoint (triEdges q₁) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q₁ hq₁)).2
  have hq₂A : Disjoint (triEdges q₂) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q₂ hq₂)).2
  let A_rem := A.erase A_R
  have hA_rem_pack : IsTrianglePacking G A_rem := hA.subset (Finset.erase_subset A_R A)
  have hq₁_disj_Arem : Disjoint (triEdges q₁) (packEdges A_rem) :=
    hq₁A.mono_right (packEdges_mono (Finset.erase_subset A_R A))
  have hq₂_disj_Arem : Disjoint (triEdges q₂) (packEdges A_rem) :=
    hq₂A.mono_right (packEdges_mono (Finset.erase_subset A_R A))
  have hd_q1_q2 : Disjoint (triEdges q₁) (triEdges q₂) := hQ.2 hq₁ hq₂ hne
  let A' : Finset (Finset V) := insert q₁ (insert q₂ A_rem)
  have hA1_pack : IsTrianglePacking G (insert q₂ A_rem) :=
    hA_rem_pack.insert hq₂G hq₂_disj_Arem
  have hq1_disj_A1 : Disjoint (triEdges q₁) (packEdges (insert q₂ A_rem)) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨hd_q1_q2, hq₁_disj_Arem⟩
  have hA'_pack : IsTrianglePacking G A' := hA1_pack.insert hq₁G hq1_disj_A1
  have hq_one_blue : ∀ q ∈ Qs, ¬ Disjoint (triEdges q) (triEdges R) → blueCount O' q = 1 := by
    intro q hq hmR
    have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).1
    have hqA : Disjoint (triEdges q) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).2
    have hq_disj_AR : Disjoint (triEdges q) (triEdges A_R) :=
      hqA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A_R, hAR, he⟩)
    have hq_ne_R : q ≠ R := by
      intro hEq
      have hr := hQr q hq; rw [hEq] at hr; have h0 := redCount_of_mem hRO; omega
    have hblue_q : (triEdges q ∩ packEdges O).card = 2 := by
      have hsum := blueCount_add_redCount (O := O) hqG.card_eq
      have hr := hQr q hq
      unfold blueCount at hsum
      omega
    have hqR_card : (triEdges q ∩ triEdges R).card = 1 :=
      card_inter_triEdges_eq_one_of_ne_of_not_disjoint hqG.card_eq (hO.1 R hRO).card_eq hq_ne_R hmR
    have hsub : triEdges q ∩ triEdges R ⊆ triEdges q ∩ packEdges O :=
      Finset.inter_subset_inter_left (fun e he => mem_packEdges_iff.mpr ⟨R, hRO, he⟩)
    have hEq_inter : triEdges q ∩ packEdges O' = (triEdges q ∩ packEdges O) \ (triEdges q ∩ triEdges R) := by
      ext e
      rw [hO'_edges]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨heq, hARe | ⟨heO, henotR⟩⟩
        · exact (Finset.disjoint_left.mp hq_disj_AR heq hARe).elim
        · exact ⟨⟨heq, heO⟩, fun h => henotR h.2⟩
      · rintro ⟨⟨heq, heO⟩, hnot⟩
        exact ⟨heq, Or.inr ⟨heO, fun heR => hnot ⟨heq, heR⟩⟩⟩
    unfold blueCount
    rw [hEq_inter, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hblue_q, hqR_card]
  have hA'_blue : ∀ T ∈ A', blueCount O' T = 1 := by
    intro T hT
    simp only [A', Finset.mem_insert] at hT
    rcases hT with rfl | rfl | hTrem
    · exact hq_one_blue T hq₁ hm1
    · exact hq_one_blue T hq₂ hm2
    · rw [Finset.mem_erase] at hTrem
      have hT_disj_AR : Disjoint (triEdges T) (triEdges A_R) := hA.2 hTrem.2 hAR hTrem.1
      have hT_disj_R : Disjoint (triEdges T) (triEdges R) := by
        by_contra hmeet
        exact hTrem.1 (A_pairs_injective_of_max_O hO hO_max hA hAb T hTrem.2 A_R hAR R hRO
          hmeet (outerPageOf_meets hR))
      have hEq_inter : triEdges T ∩ packEdges O' = triEdges T ∩ packEdges O := by
        ext e
        rw [hO'_edges]
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heT, hARe | ⟨heO, _⟩⟩
          · exact (Finset.disjoint_left.mp hT_disj_AR heT hARe).elim
          · exact ⟨heT, heO⟩
        · rintro ⟨heT, heO⟩
          exact ⟨heT, Or.inr ⟨heO, fun heR => Finset.disjoint_left.mp hT_disj_R heT heR⟩⟩
      unfold blueCount
      rw [hEq_inter]
      exact hAb T hTrem.2
  have hnq2 : q₂ ∉ A_rem := notMem_of_disjoint_packEdges hq₂G.card_eq hq₂_disj_Arem
  have hnq1 : q₁ ∉ insert q₂ A_rem := notMem_of_disjoint_packEdges hq₁G.card_eq hq1_disj_A1
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨A_R, hAR⟩
  have hle := hA_max O' A' hO'_pack hO'_card hA'_pack hA'_blue
  rw [Finset.card_insert_of_notMem hnq1, Finset.card_insert_of_notMem hnq2,
    Finset.card_erase_of_mem hAR] at hle
  omega
