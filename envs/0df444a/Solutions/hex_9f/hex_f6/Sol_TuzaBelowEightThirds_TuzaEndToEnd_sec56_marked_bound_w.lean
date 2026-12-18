-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_marked_bound_w
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:29.652485+00:00
-- url     : https://prove2.me/submissions/29115ccf-9bd0-4a5b-b5f4-b211265bd470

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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_01.hex_94.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_tetOfPriv_spec
import Theorems.hex_38.hex_99.Thm_TuzaBelowEightThirds_TuzaEndToEnd_marked_packing_lemma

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
    (lt : LexTriple G) {R_rep : Finset (Finset V)}
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep,
      hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂)
    (w : { q // q ∈ sec56_T lt } → Bool) :
    let lt_w := sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)
    let M_w := lt.O.filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)
    tau G + 9 * (lt.A.card + lt.P.card) + M_w.card + (H_L lt).card ≤ 12 * lt.O.card := by
  intro lt_w M_w
  let U_rep : Finset (TetData V) :=
    R_rep.attach.image (fun x => sec56_tetOfPriv lt (hRep_sub x.2))
  have htet_disj : ∀ (x₁ x₂ : { q // q ∈ R_rep }), x₁ ≠ x₂ →
      Disjoint (tetEdges (sec56_tetOfPriv lt (hRep_sub x₁.2)).verts)
               (tetEdges (sec56_tetOfPriv lt (hRep_sub x₂.2)).verts) := by
    intro x₁ x₂ hne
    have hqne : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
    have hs1 := sec56_tetOfPriv_spec lt (hRep_sub x₁.2)
    have hs2 := sec56_tetOfPriv_spec lt (hRep_sub x₂.2)
    have h1L : x₁.1 ∈ Q_L lt := Q_L_priv_subset lt (hRep_sub x₁.2)
    have h2L : x₂.1 ∈ Q_L lt := Q_L_priv_subset lt (hRep_sub x₂.2)
    have h1Q : x₁.1 ∈ lt.Q := Q_L_subset_Q lt h1L
    have h2Q : x₂.1 ∈ lt.Q := Q_L_subset_Q lt h2L
    have h1S : x₁.1 ∈ singleSources lt := Q_L_subset_singleSources lt h1L
    have h2S : x₂.1 ∈ singleSources lt := Q_L_subset_singleSources lt h2L
    have hhinge_disj_supp : ∀ (a b : { q // q ∈ R_rep }),
        Disjoint (hingeEdgeSet lt a.1) (triEdges b.1 ∪ triEdges (singlePage lt b.1)) := by
      intro a b
      have hsa := sec56_tetOfPriv_spec lt (hRep_sub a.2)
      have hbL : b.1 ∈ Q_L lt := Q_L_priv_subset lt (hRep_sub b.2)
      have hbQ : b.1 ∈ lt.Q := Q_L_subset_Q lt hbL
      have hbS : b.1 ∈ singleSources lt := Q_L_subset_singleSources lt hbL
      rw [hsa.2.2.2.2.2.2.2.2.1, Finset.disjoint_singleton_left, Finset.mem_union]
      rintro (heq | hePage)
      · exact hsa.2.2.2.2.2.2.2.1 (mem_packEdges_iff.mpr ⟨b.1, lt.Q_subset_K hbQ, heq⟩)
      · rw [← singleSides_union_base hbS, Finset.mem_union] at hePage
        rcases hePage with heSide | heBase
        · exact hsa.2.2.2.2.2.2.1
            (Finset.mem_sdiff.mp (singleSides_subset_freeBlue hbS heSide)).1
        · exact hsa.2.2.2.2.2.2.2.1
            (mem_packEdges_iff.mpr ⟨b.1, lt.Q_subset_K hbQ,
              sourceBaseSet_subset_triEdges lt.O b.1 heBase⟩)
    have hsupp_disj : Disjoint (triEdges x₁.1 ∪ triEdges (singlePage lt x₁.1))
        (triEdges x₂.1 ∪ triEdges (singlePage lt x₂.1)) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
        Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · exact lt.Q_pack_G.2 h1Q h2Q hqne
      · exact ((singlePage_isFreePage h2S).disjoint_packEdges_K_erase.mono_right
          (fun e he => mem_packEdges_iff.mpr
            ⟨x₁.1, Finset.mem_erase.mpr ⟨hqne, lt.Q_subset_K h1Q⟩, he⟩)).symm
      · exact (singlePage_isFreePage h1S).disjoint_packEdges_K_erase.mono_right
          (fun e he => mem_packEdges_iff.mpr
            ⟨x₂.1, Finset.mem_erase.mpr ⟨hqne.symm, lt.Q_subset_K h2Q⟩, he⟩)
      · exact Q_L_pages_pairwise_disjoint lt h1L h2L hqne
    have hhinge_disj : Disjoint (hingeEdgeSet lt x₁.1) (hingeEdgeSet lt x₂.1) := by
      rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1, Finset.disjoint_singleton]
      intro hEq
      apply hqne
      apply hRep_hinge_inj x₁.1 x₁.2 x₂.1 x₂.2
      rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1, hEq]
    rw [hs1.2.1, hs2.2.1]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hsupp_disj, (hhinge_disj_supp x₂ x₁).symm⟩,
       Finset.disjoint_union_right.mpr ⟨hhinge_disj_supp x₁ x₂, hhinge_disj⟩⟩
  have htet_inj : Set.InjOn (fun x : { q // q ∈ R_rep } => sec56_tetOfPriv lt (hRep_sub x.2))
      (R_rep.attach : Set { q // q ∈ R_rep }) := by
    intro x₁ _ x₂ _ hEq
    by_contra hne
    have hd := htet_disj x₁ x₂ hne
    have hmem := (sec56_tetOfPriv_spec lt (hRep_sub x₁.2)).2.2.1
    dsimp only at hEq
    exact Finset.disjoint_left.mp hd hmem (by rw [← hEq]; exact hmem)
  have hU_card : U_rep.card = (H_L lt).card := by
    rw [Finset.card_image_of_injOn htet_inj, Finset.card_attach, hRep_card]
  let mp : MarkedPacking G := {
    N := lt_w.K
    M := M_w
    U := U_rep
    N_packing := lt_w.K_pack
    M_packing := lt.valid.O_pack.subset (Finset.filter_subset _ _)
    M_inter_card := fun _ hσ => (Finset.mem_filter.mp hσ).2
    U_clique := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).1
    U_disj := by
      intro u₁ h1 u₂ h2 hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
      exact htet_disj x₁ x₂ (fun h => hne (by rw [h]))
    U_owner := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hqP : x.1 ∈ Q_L_priv lt := hRep_sub x.2
      have hqT : x.1 ∈ sec56_T lt := Finset.mem_union_left _ hqP
      have hqS : x.1 ∈ singleSources lt := sec56_T_subset_single lt hqT
      have hqQ : x.1 ∈ lt.Q := sec56_T_subset_Q lt hqT
      have hs := sec56_tetOfPriv_spec lt hqP
      let T := if w ⟨x.1, hqT⟩ = true then singlePage lt x.1 else x.1
      have hTK : T ∈ lt_w.K := by
        apply Finset.mem_union_right
        change T ∈ sec56_switchedP lt (sec56_flippedOf lt w)
        unfold sec56_switchedP
        cases hw : w ⟨x.1, hqT⟩
        · simp only [T, hw, Bool.false_eq_true, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨lt.Q_subset_P hqQ, ?_⟩)
          intro hmem
          have hwt := (sec56_mem_flippedOf_iff.mp hmem).2
          rw [hw] at hwt
          exact Bool.false_ne_true hwt
        · simp only [T, hw, ↓reduceIte]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (sec56_mem_flippedOf_iff.mpr ⟨hqT, hw⟩))
      refine ⟨T, hTK, ?_⟩
      ext e
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨heu, heK⟩
        rw [hs.2.1, Finset.mem_union, Finset.mem_union] at heu
        rcases heu with (heq | hePage) | heHinge
        · rw [← sourceBaseSet_union_sourceGates lt.O x.1, Finset.mem_union] at heq
          rcases heq with heBase | heGate
          · cases hw : w ⟨x.1, hqT⟩
            · simp only [T, hw, Bool.false_eq_true, ↓reduceIte]
              exact sourceBaseSet_subset_triEdges lt.O x.1 heBase
            · simp only [T, hw, ↓reduceIte]
              exact (singlePage_isFreePage hqS).2.2.1 heBase
          · have hwf := (sec56_mem_switchedK_of_gate lt w hqT heGate).mp heK
            simp only [T, hwf, Bool.false_eq_true, ↓reduceIte]
            exact sourceGates_subset_triEdges lt.O x.1 heGate
        · rw [← singleSides_union_base hqS, Finset.mem_union] at hePage
          rcases hePage with heSide | heBase
          · have hwt := (sec56_mem_switchedK_of_side lt w hqT heSide).mp heK
            simp only [T, hwt, ↓reduceIte]
            exact (Finset.mem_sdiff.mp heSide).1
          · cases hw : w ⟨x.1, hqT⟩
            · simp only [T, hw, Bool.false_eq_true, ↓reduceIte]
              exact sourceBaseSet_subset_triEdges lt.O x.1 heBase
            · simp only [T, hw, ↓reduceIte]
              exact (singlePage_isFreePage hqS).2.2.1 heBase
        · exfalso
          rw [hs.2.2.2.2.2.2.2.2.1, Finset.mem_singleton] at heHinge
          subst heHinge
          rw [sec56_packEdges_switchedK, Finset.mem_union] at heK
          rcases heK with heK1 | heK2
          · exact hs.2.2.2.2.2.2.2.1 (Finset.mem_sdiff.mp heK1).1
          · obtain ⟨q', hq'F, heSide⟩ := Finset.mem_biUnion.mp heK2
            exact hs.2.2.2.2.2.2.1
              (Finset.mem_sdiff.mp (singleSides_subset_freeBlue
                (sec56_T_subset_single lt (sec56_flippedOf_subset_T lt w hq'F)) heSide)).1
      · intro heT
        refine ⟨?_, mem_packEdges_iff.mpr ⟨T, hTK, heT⟩⟩
        rw [hs.2.1]
        cases hw : w ⟨x.1, hqT⟩
        · simp only [T, hw, Bool.false_eq_true, ↓reduceIte] at heT
          exact Finset.mem_union_left _ (Finset.mem_union_left _ heT)
        · simp only [T, hw, ↓reduceIte] at heT
          exact Finset.mem_union_left _ (Finset.mem_union_right _ heT)
    U_desig1_mem := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).2.2.1
    U_desig2_mem := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).2.2.2.1
    U_desig_vdisj := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).2.2.2.2.1
    U_desig1_notMem_M := fun u hu hmem => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hO_mem : (sec56_tetOfPriv lt (hRep_sub x.2)).desig1 ∈ packEdges lt.O :=
        packEdges_mono (Finset.filter_subset _ _) hmem
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).2.2.2.2.2.1 hO_mem
    U_desig2_notMem_M := fun u hu hmem => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hO_mem : (sec56_tetOfPriv lt (hRep_sub x.2)).desig2 ∈ packEdges lt.O :=
        packEdges_mono (Finset.filter_subset _ _) hmem
      exact (sec56_tetOfPriv_spec lt (hRep_sub x.2)).2.2.2.2.2.2.1 hO_mem
  }
  have hmark := marked_packing_lemma G mp
  have hK_card : lt_w.K.card = lt.A.card + lt.P.card := by
    rw [LexTriple.K, Finset.card_union_of_disjoint lt_w.disjoint_A_P]
    exact congrArg (lt.A.card + ·) (sec56_switchedP_card lt (sec56_flippedOf_subset_Q_L lt w))
  have hnu : nu G = lt.O.card := lt.O_card_eq_nu.symm
  change tau G + 9 * lt_w.K.card + M_w.card + U_rep.card ≤ 12 * nu G at hmark
  rw [hK_card, hU_card, hnu] at hmark
  exact hmark
