-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_row_for_unpaired
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.087839+00:00
-- url     : https://prove2.me/submissions/0cb6e38e-2eb0-4619-8d0e-29396df91149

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
import Theorems.hex_58.hex_04.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_every_root_met_by_K
import Theorems.hex_05.hex_ee.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_unpaired_at_most_one_moving_per_source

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


 theorem sec56_fixed_subset_switchedK {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    sec56_fixedEdges lt ⊆ packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)).K := by
  intro e he
  rw [sec56_packEdges_switchedK]
  rw [sec56_fixedEdges, Finset.mem_sdiff] at he
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, fun hmem => he.2 ?_⟩)
  exact Finset.biUnion_subset_biUnion_of_subset_left (sourceGates lt.O)
    (sec56_flippedOf_subset_T lt w) hmem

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

 theorem sec56_switchedK_subset_fixed_union_mov {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)).K ⊆
      sec56_fixedEdges lt ∪ (sec56_T lt).biUnion (sec56_movingEdges lt) := by
  intro e he
  rw [sec56_packEdges_switchedK] at he
  rw [Finset.mem_union] at he ⊢
  rcases he with he1 | he2
  · rw [Finset.mem_sdiff] at he1
    by_cases hG : e ∈ (sec56_T lt).biUnion (sourceGates lt.O)
    · obtain ⟨q, hqT, heq⟩ := Finset.mem_biUnion.mp hG
      exact Or.inr (Finset.mem_biUnion.mpr ⟨q, hqT, Finset.mem_union_left _ heq⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨he1.1, hG⟩)
  · obtain ⟨q, hqF, heSide⟩ := Finset.mem_biUnion.mp he2
    exact Or.inr (Finset.mem_biUnion.mpr
      ⟨q, sec56_flippedOf_subset_T lt w hqF, Finset.mem_union_right _ heSide⟩)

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


/-- Every unpaired root has at least 1 fixed occupied edge (otherwise setting
every incident moving coordinate to free leaves `R` unmet in `K_{w₀}`). -/
 theorem sec56_unpaired_has_fixed_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ unpairedRoots lt.O lt.A) :
    1 ≤ (triEdges R ∩ sec56_fixedEdges lt).card := by
  by_contra hlt
  have hemp : triEdges R ∩ sec56_fixedEdges lt = ∅ := Finset.card_eq_zero.mp (by omega)
  let w0 : { q // q ∈ sec56_T lt } → Bool := fun q =>
    decide (¬ Disjoint (triEdges R) (sourceGates lt.O q.1))
  have hmet := (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w0)).every_root_met_by_K
    (unpairedRoots_subset lt.O lt.A hR)
  obtain ⟨e, heR, heK⟩ := Finset.not_disjoint_iff.mp hmet
  have hsub := sec56_switchedK_subset_fixed_union_mov lt w0 heK
  rw [Finset.mem_union] at hsub
  rcases hsub with heFix | heMov
  · have hmem : e ∈ triEdges R ∩ sec56_fixedEdges lt := Finset.mem_inter.mpr ⟨heR, heFix⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · obtain ⟨q, hqT, heq⟩ := Finset.mem_biUnion.mp heMov
    rw [sec56_movingEdges, Finset.mem_union] at heq
    rcases heq with heGate | heSide
    · have hwf := (sec56_mem_switchedK_of_gate lt w0 hqT heGate).mp heK
      have hnd : ¬ Disjoint (triEdges R) (sourceGates lt.O q) :=
        Finset.not_disjoint_iff.mpr ⟨e, heR, heGate⟩
      have hwt : w0 ⟨q, hqT⟩ = true := by simp [w0, hnd]
      rw [hwf] at hwt
      exact Bool.false_ne_true hwt
    · have hwt := (sec56_mem_switchedK_of_side lt w0 hqT heSide).mp heK
      have hnd : ¬ Disjoint (triEdges R) (sourceGates lt.O q) := by
        simpa [w0] using hwt
      obtain ⟨e', he'R, he'Gate⟩ := Finset.not_disjoint_iff.mp hnd
      have hene : e ≠ e' := fun hEq =>
        Finset.disjoint_left.mp
          (sec56_disjoint_gates_sides lt (sec56_T_subset_Q lt hqT) (sec56_T_subset_single lt hqT))
          he'Gate (hEq ▸ heSide)
      have hsub2 : ({e, e'} : Finset (Sym2 V)) ⊆ triEdges R ∩ sec56_movingEdges lt q := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨heR, Finset.mem_union_right _ heSide⟩
        · exact Finset.mem_inter.mpr ⟨he'R, Finset.mem_union_left _ he'Gate⟩
      have hge2 : 2 ≤ (triEdges R ∩ sec56_movingEdges lt q).card := by
        have := Finset.card_le_card hsub2
        rwa [Finset.card_pair hene] at this
      have hle1 := sec56_unpaired_at_most_one_moving_per_source lt hR hqT
      omega


 theorem sec56_isMovBit_mem_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (eI : Fin (Fintype.card { q // q ∈ sec56_T lt }) ≃ { q // q ∈ sec56_T lt })
    {e : Sym2 V} {i : Fin (Fintype.card { q // q ∈ sec56_T lt })} {a : Bool}
    (hb : sec56_IsMovBit lt eI e i a)
    (w : Fin (Fintype.card { q // q ∈ sec56_T lt }) → Bool) :
    (e ∈ packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K ↔
      w i = a) ∧
    (e ∈ sec56_freeMovingEdges lt (w ∘ eI.symm) ↔ w i ≠ a) := by
  have hcomp : (w ∘ eI.symm) (eI i) = w i := by simp
  have hmem_mov : e ∈ (sec56_T lt).biUnion (sec56_movingEdges lt) := by
    refine Finset.mem_biUnion.mpr ⟨(eI i).1, (eI i).2, ?_⟩
    cases a
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ hb
  have hocc : e ∈ packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K ↔
      w i = a := by
    cases a
    · rw [sec56_mem_switchedK_of_gate lt (w ∘ eI.symm) (eI i).2 hb, hcomp]
    · rw [sec56_mem_switchedK_of_side lt (w ∘ eI.symm) (eI i).2 hb, hcomp]
  refine ⟨hocc, ?_⟩
  rw [sec56_freeMovingEdges_eq_sdiff, Finset.mem_sdiff]
  simp only [hmem_mov, true_and, hocc]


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
    (eI : Fin (Fintype.card { q // q ∈ sec56_T lt }) ≃ { q // q ∈ sec56_T lt })
    {R : Finset V} (hR : R ∈ unpairedRoots lt.O lt.A) :
    ∃ row : Tuza.Row (Fin (Fintype.card { q // q ∈ sec56_T lt })),
      ∀ w : Fin (Fintype.card { q // q ∈ sec56_T lt }) → Bool,
        row.occ w =
          ((triEdges R ∩ packEdges (sec56_switchedLex lt
            (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K).card : ℤ) ∧
        row.free w =
          ((triEdges R ∩ sec56_freeMovingEdges lt (w ∘ eI.symm)).card : ℤ) := by
  let F_fix := triEdges R ∩ sec56_fixedEdges lt
  let F_mov := triEdges R ∩ (sec56_T lt).biUnion (sec56_movingEdges lt)
  have hRO : R ∈ lt.O := unpairedRoots_subset lt.O lt.A hR
  have hRcard : (triEdges R).card = 3 := card_triEdges_of_card_three (lt.valid.O_pack.1 R hRO).card_eq
  have hdisj_fm : Disjoint F_fix F_mov :=
    (sec56_disjoint_fixed_moving lt).mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le3 : F_fix.card + F_mov.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_fm, ← hRcard]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hfix_ge1 : 1 ≤ F_fix.card := sec56_unpaired_has_fixed_edge lt hR
  have hocc_split : ∀ w : Fin (Fintype.card { q // q ∈ sec56_T lt }) → Bool,
      let K_w := packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K
      (triEdges R ∩ K_w).card = F_fix.card + (F_mov ∩ K_w).card := by
    intro w K_w
    have hEq : triEdges R ∩ K_w = F_fix ∪ (F_mov ∩ K_w) := by
      ext e
      simp only [F_fix, F_mov, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨heR, heK⟩
        have hu := sec56_switchedK_subset_fixed_union_mov lt (w ∘ eI.symm) heK
        rw [Finset.mem_union] at hu
        rcases hu with h1 | h2
        · exact Or.inl ⟨heR, h1⟩
        · exact Or.inr ⟨⟨heR, h2⟩, heK⟩
      · rintro (⟨heR, heFix⟩ | ⟨⟨heR, _⟩, heK⟩)
        · exact ⟨heR, sec56_fixed_subset_switchedK lt (w ∘ eI.symm) heFix⟩
        · exact ⟨heR, heK⟩
    rw [hEq, Finset.card_union_of_disjoint (hdisj_fm.mono_right Finset.inter_subset_left)]
  have hfree_eq : ∀ w : Fin (Fintype.card { q // q ∈ sec56_T lt }) → Bool,
      triEdges R ∩ sec56_freeMovingEdges lt (w ∘ eI.symm) =
        F_mov ∩ sec56_freeMovingEdges lt (w ∘ eI.symm) := by
    intro w
    ext e
    simp only [F_mov, Finset.mem_inter]
    constructor
    · rintro ⟨heR, heFree⟩
      rw [sec56_freeMovingEdges_eq_sdiff, Finset.mem_sdiff] at heFree
      exact ⟨⟨heR, heFree.1⟩,
        (sec56_freeMovingEdges_eq_sdiff lt (w ∘ eI.symm)).symm ▸ Finset.mem_sdiff.mpr heFree⟩
    · rintro ⟨⟨heR, _⟩, heFree⟩
      exact ⟨heR, heFree⟩
  have hmov_cases : F_mov.card = 0 ∨ F_mov.card = 1 ∨ F_mov.card = 2 := by omega
  rcases hmov_cases with h0 | h1 | h2
  · have hF0 : F_mov = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨Tuza.Row.fixed (F_fix.card : ℤ), fun w => ?_⟩
    simp only [Tuza.Row.occ, Tuza.Row.free]
    rw [hocc_split w, hfree_eq w, hF0]
    simp
  · obtain ⟨e₁, he1_eq⟩ := Finset.card_eq_one.mp h1
    have he1_mem : e₁ ∈ F_mov := he1_eq ▸ Finset.mem_singleton_self e₁
    obtain ⟨i₁, a₁, hb₁⟩ := sec56_exists_isMovBit lt eI (Finset.mem_inter.mp he1_mem).2
    have hn : (F_fix.card : ℤ) = 1 ∨ (F_fix.card : ℤ) = 2 := by omega
    refine ⟨Tuza.Row.one (F_fix.card : ℤ) hn i₁ a₁, fun w => ?_⟩
    have ⟨hocc1, hfree1⟩ := sec56_isMovBit_mem_iff lt eI hb₁ w
    simp only [Tuza.Row.occ, Tuza.Row.free]
    rw [hocc_split w, hfree_eq w, he1_eq]
    by_cases hw : w i₁ = a₁
    · have h1K : ({e₁} : Finset (Sym2 V)) ∩
          packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K = {e₁} := by
        ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hocc1.mpr hw⟩⟩
      have h1F : ({e₁} : Finset (Sym2 V)) ∩ sec56_freeMovingEdges lt (w ∘ eI.symm) = ∅ := by
        ext e; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hf⟩; exact hfree1.mp hf hw
      rw [h1K, h1F]; simp [hw]
    · have h1K : ({e₁} : Finset (Sym2 V)) ∩
          packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K = ∅ := by
        ext e; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hk⟩; exact hw (hocc1.mp hk)
      have h1F : ({e₁} : Finset (Sym2 V)) ∩ sec56_freeMovingEdges lt (w ∘ eI.symm) = {e₁} := by
        ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hfree1.mpr hw⟩⟩
      rw [h1K, h1F]; simp [hw]
  · obtain ⟨e₁, e₂, he12, he12_eq⟩ := Finset.card_eq_two.mp h2
    have he1_mem : e₁ ∈ F_mov := he12_eq ▸ by simp
    have he2_mem : e₂ ∈ F_mov := he12_eq ▸ by simp
    obtain ⟨i₁, a₁, hb₁⟩ := sec56_exists_isMovBit lt eI (Finset.mem_inter.mp he1_mem).2
    obtain ⟨i₂, a₂, hb₂⟩ := sec56_exists_isMovBit lt eI (Finset.mem_inter.mp he2_mem).2
    have hi12 : i₁ ≠ i₂ := by
      intro hEq
      subst hEq
      have hm1 : e₁ ∈ sec56_movingEdges lt (eI i₁).1 := by
        cases a₁
        · exact Finset.mem_union_left _ hb₁
        · exact Finset.mem_union_right _ hb₁
      have hm2 : e₂ ∈ sec56_movingEdges lt (eI i₁).1 := by
        cases a₂
        · exact Finset.mem_union_left _ hb₂
        · exact Finset.mem_union_right _ hb₂
      have hsub2 : ({e₁, e₂} : Finset (Sym2 V)) ⊆ triEdges R ∩ sec56_movingEdges lt (eI i₁).1 := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he1_mem).1, hm1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he2_mem).1, hm2⟩
      have hge2 : 2 ≤ (triEdges R ∩ sec56_movingEdges lt (eI i₁).1).card := by
        have := Finset.card_le_card hsub2
        rwa [Finset.card_pair he12] at this
      have hle1 := sec56_unpaired_at_most_one_moving_per_source lt hR (eI i₁).2
      omega
    have hfix1 : F_fix.card = 1 := by omega
    refine ⟨Tuza.Row.two i₁ i₂ hi12 a₁ a₂, fun w => ?_⟩
    have ⟨hocc1, hfree1⟩ := sec56_isMovBit_mem_iff lt eI hb₁ w
    have ⟨hocc2, hfree2⟩ := sec56_isMovBit_mem_iff lt eI hb₂ w
    have hpair_card : ∀ (S : Finset (Sym2 V)) (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂],
        (e₁ ∈ S ↔ p₁) → (e₂ ∈ S ↔ p₂) →
        ((({e₁, e₂} : Finset (Sym2 V)) ∩ S).card : ℤ) =
          (if p₁ then 1 else 0) + (if p₂ then 1 else 0) := by
      intro S p₁ p₂ _ _ hp1 hp2
      by_cases h1p : p₁ <;> by_cases h2p : p₂
      · have hEq : ({e₁, e₂} : Finset (Sym2 V)) ∩ S = {e₁, e₂} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hp1.mpr h1p; exact hp2.mpr h2p⟩⟩
        rw [hEq, Finset.card_pair he12]; simp [h1p, h2p]
      · have hEq : ({e₁, e₂} : Finset (Sym2 V)) ∩ S = {e₁} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heS⟩; rfl; exact (h2p (hp2.mp heS)).elim
          · rintro rfl; exact ⟨Or.inl rfl, hp1.mpr h1p⟩
        rw [hEq]; simp [h1p, h2p]
      · have hEq : ({e₁, e₂} : Finset (Sym2 V)) ∩ S = {e₂} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heS⟩; exact (h1p (hp1.mp heS)).elim; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hp2.mpr h2p⟩
        rw [hEq]; simp [h1p, h2p]
      · have hEq : ({e₁, e₂} : Finset (Sym2 V)) ∩ S = ∅ := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, heS⟩
          · exact h1p (hp1.mp heS)
          · exact h2p (hp2.mp heS)
        rw [hEq]; simp [h1p, h2p]
    simp only [Tuza.Row.occ, Tuza.Row.free]
    rw [hocc_split w, hfree_eq w, he12_eq, hfix1]
    have hK_c := hpair_card
      (packEdges (sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K)
      (w i₁ = a₁) (w i₂ = a₂) hocc1 hocc2
    have hF_c := hpair_card (sec56_freeMovingEdges lt (w ∘ eI.symm))
      (w i₁ ≠ a₁) (w i₂ ≠ a₂) hfree1 hfree2
    constructor
    · push_cast; linarith
    · rw [hF_c]; by_cases h1p : w i₁ = a₁ <;> by_cases h2p : w i₂ = a₂ <;> simp [h1p, h2p]
