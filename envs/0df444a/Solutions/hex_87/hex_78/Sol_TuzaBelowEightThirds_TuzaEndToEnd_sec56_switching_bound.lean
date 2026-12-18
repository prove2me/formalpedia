-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_switching_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:45:20.900487+00:00
-- url     : https://prove2.me/submissions/150e0c76-2198-4048-898c-2ab88ed33374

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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_ca.hex_61.Thm_TuzaBelowEightThirds_Tuza_Counts_private_bound
import Theorems.hex_72.hex_a6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_occupancy_eq
import Theorems.hex_16.hex_59.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_paired_single_occ_ge
import Theorems.hex_aa.hex_1e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound
import Theorems.hex_5a.hex_1b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_row_for_unpaired
import Theorems.hex_f9.hex_01.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_complement_paired_bound
import Theorems.hex_9f.hex_f6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_marked_bound_w

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgesAndOccupancy

variable {V : Type*} [DecidableEq V]


end BridgesAndOccupancy


section SimultaneousSwitching

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- Exact edge set of the switched combined packing `K_S = A ∪ P_S`. -/
 theorem sec56_packEdges_switchedK {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) :
    packEdges (sec56_switchedLex lt hS).K =
      (packEdges lt.K \ S.biUnion (sourceGates lt.O)) ∪ S.biUnion (singleSides lt) := by
  have hSP : S ⊆ lt.P := (hS.trans (Q_L_subset_Q lt)).trans lt.Q_subset_P
  ext e
  simp only [LexTriple.K, sec56_switchedLex, sec56_switchedP, packEdges_union,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, mem_packEdges_iff]
  constructor
  · rintro (⟨T, hTA, heT⟩ | ⟨T, hTP, heT⟩ | ⟨F, hFI, heF⟩)
    · refine Or.inl ⟨Or.inl ⟨T, hTA, heT⟩, ?_⟩
      rintro ⟨q, hqS, heq⟩
      exact Finset.disjoint_left.mp lt.disjoint_packEdges_P_A
        (mem_packEdges_iff.mpr ⟨q, hSP hqS, sourceGates_subset_triEdges lt.O q heq⟩)
        (mem_packEdges_iff.mpr ⟨T, hTA, heT⟩)
    · refine Or.inl ⟨Or.inr ⟨T, hTP.1, heT⟩, ?_⟩
      rintro ⟨q, hqS, heq⟩
      have hEq := owner_eq_of_mem_triEdges lt.P_pack_G hTP.1 (hSP hqS) heT
        (sourceGates_subset_triEdges lt.O q heq)
      exact hTP.2 (hEq ▸ hqS)
    · obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hFI
      have hqSingle := Q_L_subset_singleSources lt (hS hqS)
      rw [← singleSides_union_base hqSingle, Finset.mem_union] at heF
      rcases heF with heSide | heBase
      · exact Or.inr ⟨q, hqS, heSide⟩
      · refine Or.inl ⟨Or.inr ⟨q, hSP hqS, sourceBaseSet_subset_triEdges lt.O q heBase⟩, ?_⟩
        rintro ⟨q', hq'S, heq'⟩
        have hEq := owner_eq_of_mem_triEdges lt.P_pack_G (hSP hqS) (hSP hq'S)
          (sourceBaseSet_subset_triEdges lt.O q heBase)
          (sourceGates_subset_triEdges lt.O q' heq')
        subst hEq
        exact Finset.disjoint_left.mp (disjoint_sourceBaseSet_sourceGates lt.O q) heBase heq'
  · rintro (⟨⟨T, hTA, heT⟩ | ⟨T, hTP, heT⟩, hnotG⟩ | ⟨q, hqS, heSide⟩)
    · exact Or.inl ⟨T, hTA, heT⟩
    · by_cases hTS : T ∈ S
      · have hTq : T ∈ lt.Q := Q_L_subset_Q lt (hS hTS)
        have hTsingle : T ∈ singleSources lt := Q_L_subset_singleSources lt (hS hTS)
        rw [← sourceBaseSet_union_sourceGates lt.O T, Finset.mem_union] at heT
        rcases heT with heBase | heGate
        · refine Or.inr (Or.inr ⟨singlePage lt T, Finset.mem_image_of_mem _ hTS, ?_⟩)
          exact (singlePage_isFreePage hTsingle).2.2.1 heBase
        · exact (hnotG ⟨T, hTS, heGate⟩).elim
      · exact Or.inr (Or.inl ⟨T, ⟨hTP, hTS⟩, heT⟩)
    · have hqSingle := Q_L_subset_singleSources lt (hS hqS)
      refine Or.inr (Or.inr ⟨singlePage lt q, Finset.mem_image_of_mem _ hqS, ?_⟩)
      rw [← singleSides_union_base hqSingle]
      exact Finset.mem_union_left _ heSide


 theorem sec56_disjoint_movingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q₁ q₂ : Finset V}
    (h1 : q₁ ∈ Q_L lt) (h2 : q₂ ∈ Q_L lt) (hne : q₁ ≠ q₂) :
    Disjoint (sec56_movingEdges lt q₁) (sec56_movingEdges lt q₂) := by
  have h1s := Q_L_subset_singleSources lt h1
  have h2s := Q_L_subset_singleSources lt h2
  have h1Q := Q_L_subset_Q lt h1
  have h2Q := Q_L_subset_Q lt h2
  unfold sec56_movingEdges
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
    Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
  · exact (lt.Q_pack_G.2 h1Q h2Q hne).mono (sourceGates_subset_triEdges _ _)
      (sourceGates_subset_triEdges _ _)
  · exact sec56_disjoint_gates_sides lt h1Q h2s
  · exact (sec56_disjoint_gates_sides lt h2Q h1s).symm
  · exact (Q_L_pages_pairwise_disjoint lt h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset


 theorem sec56_mem_switchedK_of_gate {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool)
    {q : Finset V} (hq : q ∈ sec56_T lt) {e : Sym2 V} (he : e ∈ sourceGates lt.O q) :
    e ∈ packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)).K ↔
      w ⟨q, hq⟩ = false := by
  rw [sec56_packEdges_switchedK]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  have heK : e ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K (sec56_T_subset_Q lt hq),
      sourceGates_subset_triEdges lt.O q he⟩
  constructor
  · rintro (⟨_, hnotG⟩ | ⟨q', hq'F, heSide⟩)
    · cases hw : w ⟨q, hq⟩
      · rfl
      · exact (hnotG ⟨q, sec56_mem_flippedOf_iff.mpr ⟨hq, hw⟩, he⟩).elim
    · exact (Finset.disjoint_left.mp
        (sec56_disjoint_gates_sides lt (sec56_T_subset_Q lt hq)
          (sec56_T_subset_single lt (sec56_flippedOf_subset_T lt w hq'F))) he heSide).elim
  · intro hwf
    refine Or.inl ⟨heK, ?_⟩
    rintro ⟨q', hq'F, heq'⟩
    have hq'T : q' ∈ sec56_T lt := sec56_flippedOf_subset_T lt w hq'F
    have hEq : q' = q := owner_eq_of_mem_triEdges lt.Q_pack_G
      (sec56_T_subset_Q lt hq'T) (sec56_T_subset_Q lt hq)
      (sourceGates_subset_triEdges lt.O q' heq') (sourceGates_subset_triEdges lt.O q he)
    subst hEq
    obtain ⟨_, hwt⟩ := sec56_mem_flippedOf_iff.mp hq'F
    rw [hwf] at hwt
    exact Bool.false_ne_true hwt

 theorem sec56_mem_switchedK_of_side {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool)
    {q : Finset V} (hq : q ∈ sec56_T lt) {e : Sym2 V} (he : e ∈ singleSides lt q) :
    e ∈ packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)).K ↔
      w ⟨q, hq⟩ = true := by
  rw [sec56_packEdges_switchedK]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  have heNotK : e ∉ packEdges lt.K :=
    (Finset.mem_sdiff.mp (singleSides_subset_freeBlue (sec56_T_subset_single lt hq) he)).2
  constructor
  · rintro (⟨heK, _⟩ | ⟨q', hq'F, heq'⟩)
    · exact (heNotK heK).elim
    · have hq'L : q' ∈ Q_L lt := sec56_flippedOf_subset_Q_L lt w hq'F
      have hqL : q ∈ Q_L lt := sec56_T_subset_Q_L lt hq
      have hEq : q' = q := by
        by_contra hne
        exact Finset.disjoint_left.mp (Q_L_pages_pairwise_disjoint lt hq'L hqL hne)
          (Finset.mem_sdiff.mp heq').1 (Finset.mem_sdiff.mp he).1
      subst hEq
      exact (sec56_mem_flippedOf_iff.mp hq'F).2
  · intro hwt
    exact Or.inr ⟨q, sec56_mem_flippedOf_iff.mpr ⟨hq, hwt⟩, he⟩


 theorem sec56_freeMovingEdges_eq_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    sec56_freeMovingEdges lt w =
      (sec56_T lt).biUnion (sec56_movingEdges lt) \
        packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)).K := by
  ext e
  simp only [sec56_freeMovingEdges, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hqT, heq⟩
    simp only [hqT, ↓reduceDIte] at heq
    cases hw : w ⟨q, hqT⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at heq
      refine ⟨⟨q, hqT, Finset.mem_union_right _ heq⟩, ?_⟩
      rw [sec56_mem_switchedK_of_side lt w hqT heq, hw]
      exact Bool.false_ne_true
    · simp only [hw, ↓reduceIte] at heq
      refine ⟨⟨q, hqT, Finset.mem_union_left _ heq⟩, ?_⟩
      rw [sec56_mem_switchedK_of_gate lt w hqT heq, hw]
      exact Bool.false_ne_true.symm
  · rintro ⟨⟨q, hqT, heMov⟩, hnotK⟩
    refine ⟨q, hqT, ?_⟩
    simp only [hqT, ↓reduceDIte]
    rw [sec56_movingEdges, Finset.mem_union] at heMov
    rcases heMov with heGate | heSide
    · have hne : w ⟨q, hqT⟩ ≠ false := fun hwf =>
        hnotK ((sec56_mem_switchedK_of_gate lt w hqT heGate).mpr hwf)
      have hwt : w ⟨q, hqT⟩ = true := by cases hw : w ⟨q, hqT⟩ <;> simp_all
      simpa [hwt] using heGate
    · have hne : w ⟨q, hqT⟩ ≠ true := fun hwt =>
        hnotK ((sec56_mem_switchedK_of_side lt w hqT heSide).mpr hwt)
      have hwf : w ⟨q, hqT⟩ = false := by cases hw : w ⟨q, hqT⟩ <;> simp_all
      simpa [hwf] using heSide

 theorem sec56_freeMovingEdges_subset_blue {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    sec56_freeMovingEdges lt w ⊆ packEdges lt.O := by
  intro e he
  rw [sec56_freeMovingEdges_eq_sdiff, Finset.mem_sdiff] at he
  obtain ⟨q, hqT, heMov⟩ := Finset.mem_biUnion.mp he.1
  rw [sec56_movingEdges, Finset.mem_union] at heMov
  rcases heMov with heGate | heSide
  · exact (Finset.mem_inter.mp heGate).2
  · exact (Finset.mem_sdiff.mp (singleSides_subset_freeBlue (sec56_T_subset_single lt hqT) heSide)).1

 theorem sec56_card_freeMovingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    (sec56_freeMovingEdges lt w).card = 2 * (sec56_T lt).card := by
  unfold sec56_freeMovingEdges
  have hpw : Set.PairwiseDisjoint (sec56_T lt : Set (Finset V))
      (fun q => if hq : q ∈ sec56_T lt then
        if w ⟨q, hq⟩ = true then sourceGates lt.O q else singleSides lt q else ∅) := by
    intro q₁ h1 q₂ h2 hne
    have h1' : q₁ ∈ sec56_T lt := Finset.mem_coe.mp h1
    have h2' : q₂ ∈ sec56_T lt := Finset.mem_coe.mp h2
    dsimp only [Function.onFun]
    simp only [h1', h2', ↓reduceDIte]
    have hsub1 : (if w ⟨q₁, h1'⟩ = true then sourceGates lt.O q₁ else singleSides lt q₁) ⊆
        sec56_movingEdges lt q₁ := by
      split_ifs <;> [exact Finset.subset_union_left; exact Finset.subset_union_right]
    have hsub2 : (if w ⟨q₂, h2'⟩ = true then sourceGates lt.O q₂ else singleSides lt q₂) ⊆
        sec56_movingEdges lt q₂ := by
      split_ifs <;> [exact Finset.subset_union_left; exact Finset.subset_union_right]
    exact (sec56_disjoint_movingEdges lt (sec56_T_subset_Q_L lt h1')
      (sec56_T_subset_Q_L lt h2') hne).mono hsub1 hsub2
  rw [Finset.card_biUnion hpw]
  have hsum : ∑ q ∈ sec56_T lt,
      (if hq : q ∈ sec56_T lt then
        if w ⟨q, hq⟩ = true then sourceGates lt.O q else singleSides lt q else ∅).card =
      ∑ _q ∈ sec56_T lt, 2 := by
    apply Finset.sum_congr rfl
    intro q hqT
    simp only [hqT, ↓reduceDIte]
    split_ifs
    · exact card_sourceGates (lt.Q_pack_G.1 q (sec56_T_subset_Q lt hqT)).card_eq
        (mem_Q_iff.mp (sec56_T_subset_Q lt hqT)).2
    · exact card_singleSides (sec56_T_subset_single lt hqT)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]


end SimultaneousSwitching


section FreePageGraph

variable {V : Type*} [DecidableEq V]


end FreePageGraph

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V))
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep,
      hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂) :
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
    let v_T_ex : ℤ :=
      (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card
    0 ≤ c.B ∧
    2 * ((Q_L_priv lt).card + (Q_L_safe lt).card : ℤ) ≤
      c.V + v_T_ex + c.j + 5 * c.B - 5 * c.eta := by
  classical
  intro c v_T_ex
  let nI := Fintype.card { q // q ∈ sec56_T lt }
  let nR := Fintype.card { R // R ∈ unpairedRoots lt.O lt.A }
  let eI : Fin nI ≃ { q // q ∈ sec56_T lt } := (Fintype.equivFin _).symm
  let eR : Fin nR ≃ { R // R ∈ unpairedRoots lt.O lt.A } := (Fintype.equivFin _).symm
  have hex_rows : ∀ r : Fin nR, ∃ row : Tuza.Row (Fin nI),
      ∀ w : Fin nI → Bool,
        row.occ w = ((triEdges (eR r).1 ∩ packEdges (sec56_switchedLex lt
          (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K).card : ℤ) ∧
        row.free w = ((triEdges (eR r).1 ∩ sec56_freeMovingEdges lt (w ∘ eI.symm)).card : ℤ) :=
    fun r => sec56_exists_row_for_unpaired lt eI (eR r).2
  choose rows hrows using hex_rows
  have hdata : ∀ w : Fin nI → Bool,
      Tuza.Counts.Census c (Q_L_priv lt).card (Q_L_safe lt).card v_T_ex rows w := by
    intro w
    let w' : { q // q ∈ sec56_T lt } → Bool := w ∘ eI.symm
    let S_w := sec56_flippedOf lt w'
    have hS_w : S_w ⊆ Q_L lt := sec56_flippedOf_subset_Q_L lt w'
    let lt_w := sec56_switchedLex lt hS_w
    let M1 := lt.O.filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)
    let M3 := lt.O.filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 3)
    let u' : ℤ := (touchedPairedRoots lt.O lt.A lt_w.Q).card
    have hQ_card : lt_w.Q.card = lt.Q.card := by
      change (Q lt.O (sec56_switchedP lt S_w)).card = lt.Q.card
      rw [sec56_Q_switchedP_eq lt hS_w, sec56_switchedQ_card lt hS_w]
    have hP_card : lt_w.P.card = lt.P.card := sec56_switchedP_card lt hS_w
    have hocc_w : 2 * c.k - (M1.card : ℤ) + (M3.card : ℤ) =
        3 * (c.a + c.m) - 2 * c.a - c.p := by
      have h := sec56_occupancy_eq lt_w
      dsimp only at h
      change 2 * (lt.O.card : ℤ) - (M1.card : ℤ) + (M3.card : ℤ) =
        3 * ((lt.A.card : ℤ) + lt_w.P.card) - 2 * lt.A.card - lt_w.Q.card at h
      rw [hP_card, hQ_card] at h
      exact h
    have hmark_w : c.tau + 9 * (c.a + c.m) + (M1.card : ℤ) + c.j ≤ 12 * c.k := by
      have h := sec56_marked_bound_w lt hRep_sub hRep_card hRep_hinge_inj w'
      dsimp only [c]
      dsimp only at h
      exact_mod_cast h
    have hreg_w : c.tau + c.a + u' ≤ 3 * c.k := by
      have h := regional_bound lt_w.valid.O_pack lt_w.O_card_eq_nu lt_w.valid.A_pack
        lt_w.valid.A_one_blue lt_w.Q_pack_H (fun q hq => (mem_Q_iff.mp hq).2)
      dsimp only [c, u']
      exact_mod_cast h
    -- Helper: relate `Fin nR` sums to `Finset` sums over `unpairedRoots lt.O lt.A`.
    have hsum_unp_occ1 :
        (∑ r : Fin nR, (if (rows r).occ w = 1 then (1 : ℤ) else 0)) =
        (((unpairedRoots lt.O lt.A).filter
          (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)).card : ℤ) := by
      have h1 : (∑ r : Fin nR, (if (rows r).occ w = 1 then (1 : ℤ) else 0)) =
          ∑ R : { R // R ∈ unpairedRoots lt.O lt.A },
            (if ((triEdges R.1 ∩ packEdges lt_w.K).card : ℤ) = 1 then (1 : ℤ) else 0) := by
        rw [← Equiv.sum_comp eR]
        apply Finset.sum_congr rfl
        intro r _
        rw [(hrows r w).1]
      rw [h1, Finset.sum_coe_sort (unpairedRoots lt.O lt.A)
        (fun R => if ((triEdges R ∩ packEdges lt_w.K).card : ℤ) = 1 then (1 : ℤ) else 0)]
      rw [Finset.sum_boole]
      congr 2
      ext R
      simp
    have hsum_unp_occ3 :
        (∑ r : Fin nR, (if (rows r).occ w = 3 then (3 : ℤ) else 0)) =
        3 * (((unpairedRoots lt.O lt.A).filter
          (fun R => (triEdges R ∩ packEdges lt_w.K).card = 3)).card : ℤ) := by
      have h1 : (∑ r : Fin nR, (if (rows r).occ w = 3 then (3 : ℤ) else 0)) =
          ∑ R : { R // R ∈ unpairedRoots lt.O lt.A },
            (if ((triEdges R.1 ∩ packEdges lt_w.K).card : ℤ) = 3 then (3 : ℤ) else 0) := by
        rw [← Equiv.sum_comp eR]
        apply Finset.sum_congr rfl
        intro r _
        rw [(hrows r w).1]
      rw [h1, Finset.sum_coe_sort (unpairedRoots lt.O lt.A)
        (fun R => if ((triEdges R ∩ packEdges lt_w.K).card : ℤ) = 3 then (3 : ℤ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      congr 3
      ext R
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      omega
    have hsum_unp_free :
        (∑ r : Fin nR, (rows r).free w) =
        ((sec56_freeMovingEdges lt w' ∩ packEdges (unpairedRoots lt.O lt.A)).card : ℤ) := by
      have h1 : (∑ r : Fin nR, (rows r).free w) =
          ∑ R ∈ unpairedRoots lt.O lt.A,
            ((triEdges R ∩ sec56_freeMovingEdges lt w').card : ℤ) := by
        rw [← Finset.sum_coe_sort (unpairedRoots lt.O lt.A)
          (fun R => ((triEdges R ∩ sec56_freeMovingEdges lt w').card : ℤ))]
        rw [← Equiv.sum_comp eR]
        apply Finset.sum_congr rfl
        intro r _
        exact (hrows r w).2
      rw [h1, ← Nat.cast_sum]
      congr 1
      have hpw : Set.PairwiseDisjoint (unpairedRoots lt.O lt.A : Set (Finset V))
          (fun R => triEdges R ∩ sec56_freeMovingEdges lt w') := fun R₁ h1 R₂ h2 hne =>
        (lt.valid.O_pack.2 (unpairedRoots_subset lt.O lt.A h1)
          (unpairedRoots_subset lt.O lt.A h2) hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_biUnion hpw]
      congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_packEdges_iff]
      constructor
      · rintro ⟨R, hRu, heR, heF⟩; exact ⟨heF, R, hRu, heR⟩
      · rintro ⟨heF, R, hRu, heR⟩; exact ⟨R, hRu, heR, heF⟩
    -- Split `M1` into paired and unpaired roots
    have hM1_split :
        ((pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)).card +
        ((unpairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)).card =
        M1.card := by
      have hd : Disjoint
          ((pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1))
          ((unpairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)) :=
        Finset.sdiff_disjoint.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hu :
          ((pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)) ∪
          ((unpairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)) =
          M1 := by
        rw [← Finset.filter_union]
        congr 1
        unfold unpairedRoots
        exact Finset.union_sdiff_of_subset (pairedRoots_subset lt.O lt.A)
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hpaired_w : c.a - u' - 2 * (c.m - c.p) ≤
        (M1.card : ℤ) - ∑ r : Fin nR, (if (rows r).occ w = 1 then (1 : ℤ) else 0) := by
      have hp := sec56_paired_single_occ_ge lt_w
      dsimp only at hp
      change (lt.A.card : ℤ) - u' - 2 * ((lt_w.P.card : ℤ) - lt_w.Q.card) ≤
        (((pairedRoots lt.O lt.A).filter
          (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)).card : ℤ) at hp
      rw [hP_card, hQ_card] at hp
      rw [hsum_unp_occ1]
      dsimp only [c]
      omega
    have hsub_full_w :
        (∑ r : Fin nR, (if (rows r).occ w = 3 then (3 : ℤ) else 0)) ≤ 3 * (M3.card : ℤ) := by
      rw [hsum_unp_occ3]
      have hle : ((unpairedRoots lt.O lt.A).filter
          (fun R => (triEdges R ∩ packEdges lt_w.K).card = 3)).card ≤ M3.card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (unpairedRoots_subset lt.O lt.A))
      omega
    have hcomp_w : 2 * ((Q_L_priv lt).card + (Q_L_safe lt).card : ℤ) ≤
        c.V + v_T_ex + ∑ r : Fin nR, (rows r).free w := by
      have hfree_split :
          (sec56_freeMovingEdges lt w' ∩ packEdges (pairedRoots lt.O lt.A)).card +
          (sec56_freeMovingEdges lt w' ∩ packEdges (unpairedRoots lt.O lt.A)).card =
          2 * ((Q_L_priv lt).card + (Q_L_safe lt).card) := by
        have hd_edges : Disjoint (packEdges (pairedRoots lt.O lt.A))
            (packEdges (unpairedRoots lt.O lt.A)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨R₁, hR₁, he₁⟩ := mem_packEdges_iff.mp h1
          obtain ⟨R₂, hR₂, he₂⟩ := mem_packEdges_iff.mp h2
          have hEq := owner_eq_of_mem_triEdges lt.valid.O_pack
            (pairedRoots_subset lt.O lt.A hR₁) (unpairedRoots_subset lt.O lt.A hR₂) he₁ he₂
          exact (Finset.mem_sdiff.mp hR₂).2 (hEq ▸ hR₁)
        have hd : Disjoint (sec56_freeMovingEdges lt w' ∩ packEdges (pairedRoots lt.O lt.A))
            (sec56_freeMovingEdges lt w' ∩ packEdges (unpairedRoots lt.O lt.A)) :=
          hd_edges.mono Finset.inter_subset_right Finset.inter_subset_right
        have hu : (sec56_freeMovingEdges lt w' ∩ packEdges (pairedRoots lt.O lt.A)) ∪
            (sec56_freeMovingEdges lt w' ∩ packEdges (unpairedRoots lt.O lt.A)) =
            sec56_freeMovingEdges lt w' := by
          rw [← Finset.inter_union_distrib_left, ← packEdges_union]
          have hO_u : pairedRoots lt.O lt.A ∪ unpairedRoots lt.O lt.A = lt.O :=
            Finset.union_sdiff_of_subset (pairedRoots_subset lt.O lt.A)
          rw [hO_u, Finset.inter_eq_left.mpr (sec56_freeMovingEdges_subset_blue lt w')]
        rw [← Finset.card_union_of_disjoint hd, hu, sec56_card_freeMovingEdges lt w', sec56_card_T lt]
      have hcb := sec56_complement_paired_bound lt hRep_sub w'
      dsimp only at hcb
      rw [hsum_unp_free]
      change 2 * ((Q_L_priv lt).card + (Q_L_safe lt).card : ℤ) ≤
        ((3 * (lt.O.card : ℤ) - tau G - lt.A.card) - (touchedPairedRoots lt.O lt.A lt.Q).card +
          (R_rep ∩ links lt.O lt.A lt.Q).card) +
        ((sec56_T lt \ R_rep) ∩ links lt.O lt.A lt.Q).card +
        ((sec56_freeMovingEdges lt w' ∩ packEdges (unpairedRoots lt.O lt.A)).card : ℤ)
      omega
    exact {
      c1 := M1.card
      c3 := M3.card
      touched := u'
      full_nonneg := Int.natCast_nonneg _
      occupied := hocc_w
      marked := hmark_w
      regional := hreg_w
      paired := hpaired_w
      subset_full := hsub_full_w
      complement := hcomp_w
    }
  exact Tuza.Counts.private_bound c (Q_L_priv lt).card (Q_L_safe lt).card v_T_ex rows hdata
