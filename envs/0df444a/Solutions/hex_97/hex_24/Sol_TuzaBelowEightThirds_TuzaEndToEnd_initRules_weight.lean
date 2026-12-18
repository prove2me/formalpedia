-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.initRules_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:07:17.239467+00:00
-- url     : https://prove2.me/submissions/ff9394ea-cc53-46e4-a612-3d7d075ae065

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
import Theorems.hex_fd.hex_0b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_noncross_edge
import Theorems.hex_95.hex_a1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_cross_edge

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


theorem oppositeEdgeSet_triple {u v z x : V}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hux : u ≠ x) (hvx : v ≠ x) (hzx : z ≠ x) :
    oppositeEdgeSet ({u, v, z} : Finset V) {u, v, x} = {s(z, x)} := by
  have h1 : ({u, v, z} : Finset V) \ {u, v, x} = {z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr (Or.inl rfl))).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro (h | h | h)
      · exact huz h.symm
      · exact hvz h.symm
      · exact hzx h
  have h2 : ({u, v, x} : Finset V) \ {u, v, z} = {x} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr (Or.inl rfl))).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro (h | h | h)
      · exact hux h.symm
      · exact hvx h.symm
      · exact hzx h.symm
  have _ := huv
  simp [oppositeEdgeSet, h1, h2]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


theorem card_E0 {G : SimpleGraph V} {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    (E0 O A Qs).card = 3 * O.card + 2 * A.card + Qs.card := by
  have hQ_G : IsTrianglePacking G Qs := (isTrianglePacking_deleteEdges_iff.mp hQ).1
  have hQ_A : Disjoint (packEdges Qs) (packEdges A) := (isTrianglePacking_deleteEdges_iff.mp hQ).2
  have hdisj_bases : Disjoint (packEdges O ∪ packEdges A) (selectedBases O Qs) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_right]
      intro e he
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_sdiff.mp hq).2
    · rw [Finset.disjoint_right]
      intro e he heA
      obtain ⟨q, hqQs, hq⟩ := Finset.mem_biUnion.mp he
      exact Finset.disjoint_left.mp hQ_A (mem_packEdges_iff.mpr ⟨q, hqQs, (Finset.mem_sdiff.mp hq).1⟩) heA
  have hOA_eq : packEdges O ∪ packEdges A = packEdges O ∪ (packEdges A \ packEdges O) := by
    ext e; by_cases h : e ∈ packEdges O <;> simp [h]
  have hA_sdiff : packEdges A \ packEdges O = A.biUnion (fun T => triEdges T \ packEdges O) := by
    ext e
    simp only [Finset.mem_sdiff, mem_packEdges_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨T, hTA, heT⟩, hnotO⟩
      exact ⟨T, hTA, heT, hnotO⟩
    · rintro ⟨T, hTA, heT, hnotO⟩
      exact ⟨⟨T, hTA, heT⟩, hnotO⟩
  have hA_sdiff_card : (packEdges A \ packEdges O).card = 2 * A.card := by
    rw [hA_sdiff, Finset.card_biUnion]
    · have hsum : ∑ T ∈ A, (triEdges T \ packEdges O).card = ∑ _T ∈ A, 2 := by
        refine Finset.sum_congr rfl (fun T hTA => ?_)
        have h1 := blueCount_add_redCount (O := O) (hA.1 T hTA).card_eq
        have hb := hAb T hTA
        unfold redCount at h1
        omega
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro T₁ h1 T₂ h2 hne
      exact (hA.2 h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [E0, Finset.card_union_of_disjoint hdisj_bases, hOA_eq,
    Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    card_packEdges_of_packing hO, hA_sdiff_card, card_selectedBases hQ_G hQr]


theorem oppositeEdgeSet_card_one_of_paired {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    {R : Finset V} (hR : R ∈ pairedRoots O A) :
    ∃ e : Sym2 V, oppositeEdgeSet R (outerPageOf O A R) = {e} ∧ ¬ e.IsDiag := by
  obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, _⟩ :=
    two_tris_sharing_edge_destruct
      (hO.1 R (pairedRoots_subset O A hR)).card_eq
      (hA.1 _ (outerPageOf_mem hR)).card_eq
      (outerPageOf_ne_root hO hAb hR).symm
      (fun hd => outerPageOf_meets hR hd.symm)
  refine ⟨s(z, x), ?_, by simpa [Sym2.mk_isDiag_iff] using hzx⟩
  rw [hAReq, hReq, oppositeEdgeSet_triple huv huz hvz hux hvx hzx]


theorem card_designatedPositions [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1) :
    (designatedPositions G O A Qs).card = (Phi G O A Qs).card := by
  refine Finset.card_image_of_injOn (fun e₁ h1 e₂ h2 hEq => ?_)
  have ⟨hR1, he1⟩ := designatedPosOf_spec h1
  have ⟨_, he2⟩ := designatedPosOf_spec h2
  rw [← hEq] at he2
  obtain ⟨e0, he0, _⟩ := oppositeEdgeSet_card_one_of_paired hO hA hAb hR1
  rw [he0, Finset.mem_singleton] at he1 he2
  exact he1.trans he2.symm

theorem card_unmarkedSpines [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1) :
    (Phi G O A Qs).card ≤ A.card ∧
    (unmarkedSpines G O A Qs).card + (Phi G O A Qs).card = A.card := by
  have hpw : Set.PairwiseDisjoint (ordinaryPositions G O A Qs : Set (Finset V))
      (fun R => spineEdgeSet O A R) := by
    intro R₁ h1 R₂ h2 hne
    have h1O := pairedRoots_subset O A (Finset.mem_sdiff.mp (Finset.mem_coe.mp h1)).1
    have h2O := pairedRoots_subset O A (Finset.mem_sdiff.mp (Finset.mem_coe.mp h2)).1
    exact (hO.2 h1O h2O hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard_unm : (unmarkedSpines G O A Qs).card = (ordinaryPositions G O A Qs).card := by
    rw [unmarkedSpines, Finset.card_biUnion hpw]
    have hsum : ∑ R ∈ ordinaryPositions G O A Qs, (spineEdgeSet O A R).card =
        ∑ _R ∈ ordinaryPositions G O A Qs, 1 := by
      refine Finset.sum_congr rfl (fun R hR => ?_)
      rw [spineEdgeSet_eq_singleton hO hA hAb (Finset.mem_sdiff.mp hR).1, Finset.card_singleton]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  have hsub : designatedPositions G O A Qs ⊆ pairedRoots O A := designatedPositions_subset
  have hdes_card := card_designatedPositions (G := G) (Qs := Qs) hO hA hAb
  have hp_card := card_pairedRoots_eq hO hO_max hA hAb
  have hle : (designatedPositions G O A Qs).card ≤ (pairedRoots O A).card :=
    Finset.card_le_card hsub
  have hord_card : (ordinaryPositions G O A Qs).card + (designatedPositions G O A Qs).card =
      (pairedRoots O A).card := by
    have hU : ordinaryPositions G O A Qs ∪ designatedPositions G O A Qs = pairedRoots O A :=
      Finset.sdiff_union_of_subset hsub
    have hdisj : Disjoint (ordinaryPositions G O A Qs) (designatedPositions G O A Qs) :=
      Finset.sdiff_disjoint
    rw [← Finset.card_union_of_disjoint hdisj, hU]
  omega


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    8 * ((initRules G O A Qs).map ruleCount).sum =
      4 * (3 * O.card + 3 * A.card + Qs.card) * 2 ^ Fintype.card V := by
  have hsum_map : ∀ (L : List (ColorRule V)),
      (∀ r ∈ L, 8 * ruleCount r = 4 * 2 ^ Fintype.card V) →
      8 * (L.map ruleCount).sum = 4 * L.length * 2 ^ Fintype.card V := by
    intro L hL
    induction L with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      rw [hL r (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem r hx))]
      ring
  have hEinit_sub := E_init_subset_edgeFinset (Qs := Qs) hO hA hQ
  have hunm_sub : unmarkedSpines G O A Qs ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨R, hR, heR⟩ := Finset.mem_biUnion.mp he
    have hRO : R ∈ O := pairedRoots_subset O A (Finset.mem_sdiff.mp hR).1
    exact hO.packEdges_subset_edgeFinset
      (mem_packEdges_iff.mpr ⟨R, hRO, (Finset.mem_inter.mp heR).1⟩)
  have h1 : ∀ r ∈ (E_init G O A Qs).toList.map (fun e => (⟨e, fun c => !isCross c e⟩ : ColorRule V)),
      8 * ruleCount r = 4 * 2 ^ Fintype.card V := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact ruleCount_noncross_edge
      (not_isDiag_of_mem_edgeFinset (hEinit_sub (Finset.mem_toList.mp he)))
  have h2 : ∀ r ∈ (unmarkedSpines G O A Qs).toList.map (fun e => (⟨e, fun c => isCross c e⟩ : ColorRule V)),
      8 * ruleCount r = 4 * 2 ^ Fintype.card V := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact ruleCount_cross_edge
      (not_isDiag_of_mem_edgeFinset (hunm_sub (Finset.mem_toList.mp he)))
  have hall : ∀ r ∈ initRules G O A Qs, 8 * ruleCount r = 4 * 2 ^ Fintype.card V := by
    intro r hr
    rw [initRules, List.mem_append] at hr
    rcases hr with hr | hr
    · exact h1 r hr
    · exact h2 r hr
  rw [hsum_map _ hall, initRules, List.length_append, List.length_map, List.length_map,
    Finset.length_toList, Finset.length_toList]
  have hdisj_Phi : Disjoint (E0 O A Qs) (Phi G O A Qs) := by
    rw [Finset.disjoint_right]
    intro e he
    exact (Finset.mem_filter.mp he).2.2
  have hEinit_card : (E_init G O A Qs).card =
      3 * O.card + 2 * A.card + Qs.card + (Phi G O A Qs).card := by
    rw [E_init, Finset.card_union_of_disjoint hdisj_Phi, card_E0 hO hA hAb hQ hQr]
  have ⟨_, hunm_add⟩ := card_unmarkedSpines (G := G) (Qs := Qs) hO hO_max hA hAb
  have hlen : (E_init G O A Qs).card + (unmarkedSpines G O A Qs).card =
      3 * O.card + 3 * A.card + Qs.card := by omega
  rw [hlen]
