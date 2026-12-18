-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_occupancy_eq
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:06.626463+00:00
-- url     : https://prove2.me/submissions/ba4ba78f-23d3-4852-80e9-89a1f71b8443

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
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_58.hex_04.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_every_root_met_by_K
import Theorems.hex_73.hex_30.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_blueEdgesP_add_Q

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G) :
    let c1 : ℤ := (lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)).card
    let c3 : ℤ := (lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 3)).card
    2 * (lt.O.card : ℤ) - c1 + c3 =
      3 * ((lt.A.card : ℤ) + lt.P.card) - 2 * lt.A.card - lt.Q.card := by
  intro c1 c3
  let S1 := lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)
  let S2 := lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 2)
  let S3 := lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 3)
  have hrange : ∀ R ∈ lt.O,
      (triEdges R ∩ packEdges lt.K).card = 1 ∨
      (triEdges R ∩ packEdges lt.K).card = 2 ∨
      (triEdges R ∩ packEdges lt.K).card = 3 := by
    intro R hR
    have hpos : 0 < (triEdges R ∩ packEdges lt.K).card := by
      rw [Finset.card_pos]
      exact Finset.not_disjoint_iff_nonempty_inter.mp (lt.every_root_met_by_K hR)
    have hle3 : (triEdges R ∩ packEdges lt.K).card ≤ 3 := by
      calc
        (triEdges R ∩ packEdges lt.K).card ≤ (triEdges R).card :=
          Finset.card_le_card Finset.inter_subset_left
        _ = 3 := card_triEdges_of_card_three (lt.valid.O_pack.1 R hR).card_eq
    omega
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro R h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro R h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro R h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hO_part : lt.O = S1 ∪ S2 ∪ S3 := by
    ext R
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hR
      rcases hrange R hR with h | h | h
      · exact Or.inl (Or.inl ⟨hR, h⟩)
      · exact Or.inl (Or.inr ⟨hR, h⟩)
      · exact Or.inr ⟨hR, h⟩
    · rintro ((⟨hR, _⟩ | ⟨hR, _⟩) | ⟨hR, _⟩) <;> exact hR
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hcard_O : lt.O.card = S1.card + S2.card + S3.card := by
    conv_lhs => rw [hO_part]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hsum_roots :
      ∑ R ∈ lt.O, (triEdges R ∩ packEdges lt.K).card = S1.card + 2 * S2.card + 3 * S3.card := by
    conv_lhs => rw [hO_part]
    rw [Finset.sum_union hd12_3, Finset.sum_union hd12]
    have h1 : ∑ R ∈ S1, (triEdges R ∩ packEdges lt.K).card = S1.card := by
      rw [Finset.sum_congr rfl (fun R hR => (Finset.mem_filter.mp hR).2),
        Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ R ∈ S2, (triEdges R ∩ packEdges lt.K).card = 2 * S2.card := by
      rw [Finset.sum_congr rfl (fun R hR => (Finset.mem_filter.mp hR).2)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ R ∈ S3, (triEdges R ∩ packEdges lt.K).card = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun R hR => (Finset.mem_filter.mp hR).2)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2, h3]
  have hbiUnion_O : lt.O.biUnion (fun R => triEdges R ∩ packEdges lt.K) =
      packEdges lt.O ∩ packEdges lt.K := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_inter, mem_packEdges_iff]
    constructor
    · rintro ⟨R, hRO, heR, heK⟩; exact ⟨⟨R, hRO, heR⟩, heK⟩
    · rintro ⟨⟨R, hRO, heR⟩, heK⟩; exact ⟨R, hRO, heR, heK⟩
  have hpw_O : Set.PairwiseDisjoint (lt.O : Set (Finset V))
      (fun R => triEdges R ∩ packEdges lt.K) := fun R₁ h1 R₂ h2 hne =>
    (lt.valid.O_pack.2 h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_eq_inter :
      ∑ R ∈ lt.O, (triEdges R ∩ packEdges lt.K).card = (packEdges lt.O ∩ packEdges lt.K).card := by
    rw [← Finset.card_biUnion hpw_O, hbiUnion_O]
  have hK_split : packEdges lt.O ∩ packEdges lt.K =
      (packEdges lt.O ∩ packEdges lt.A) ∪ (packEdges lt.O ∩ packEdges lt.P) := by
    rw [packEdges_union, Finset.inter_union_distrib_left]
  have hdisj_OA_OP : Disjoint (packEdges lt.O ∩ packEdges lt.A) (packEdges lt.O ∩ packEdges lt.P) :=
    lt.disjoint_packEdges_P_A.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard_OA : (packEdges lt.O ∩ packEdges lt.A).card = lt.A.card := by
    have hbiU : lt.A.biUnion (fun T => triEdges T ∩ packEdges lt.O) =
        packEdges lt.O ∩ packEdges lt.A := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_packEdges_iff]
      constructor
      · rintro ⟨T, hTA, heT, heO⟩; exact ⟨heO, T, hTA, heT⟩
      · rintro ⟨heO, T, hTA, heT⟩; exact ⟨T, hTA, heT, heO⟩
    have hpw_A : Set.PairwiseDisjoint (lt.A : Set (Finset V))
        (fun T => triEdges T ∩ packEdges lt.O) := fun T₁ h1 T₂ h2 hne =>
      (lt.valid.A_pack.2 h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hbiU, Finset.card_biUnion hpw_A]
    have h1 : ∀ T ∈ lt.A, (triEdges T ∩ packEdges lt.O).card = 1 :=
      fun T hT => lt.valid.A_one_blue T hT
    rw [Finset.sum_congr rfl h1]; simp
  have hcard_OP : (packEdges lt.O ∩ packEdges lt.P).card + lt.Q.card = 3 * lt.P.card := by
    rw [Finset.inter_comm]
    exact card_blueEdgesP_add_Q lt
  have hcard_OK : (packEdges lt.O ∩ packEdges lt.K).card + lt.Q.card =
      lt.A.card + 3 * lt.P.card := by
    rw [hK_split, Finset.card_union_of_disjoint hdisj_OA_OP, hcard_OA]
    omega
  have hnat : S1.card + 2 * S2.card + 3 * S3.card + lt.Q.card = lt.A.card + 3 * lt.P.card := by
    rw [← hsum_roots, hsum_eq_inter, hcard_OK]
  have hS1 : c1 = (S1.card : ℤ) := rfl
  have hS3 : c3 = (S3.card : ℤ) := rfl
  omega
