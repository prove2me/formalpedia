-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.boundary_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:44:27.2124+00:00
-- url     : https://prove2.me/submissions/72bf87da-81a8-4b78-b015-527c92481748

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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_fd.hex_0b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_noncross_edge
import Theorems.hex_95.hex_a1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_cross_edge
import Theorems.hex_97.hex_24.Thm_TuzaBelowEightThirds_TuzaEndToEnd_initRules_weight
import Theorems.hex_24.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_konig_boundary_cover
import Theorems.hex_d2.hex_72.Thm_TuzaBelowEightThirds_TuzaEndToEnd_outside_H_covered_or_boundary
import Theorems.hex_ff.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound_mu

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


theorem zeroFreePageGateRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    8 * ((zeroFreePageGateRules G lt.O lt.A lt.P).map ruleCount).sum =
      8 * (zeroFreePageSources G lt.O lt.A lt.P).card * 2 ^ Fintype.card V := by
  have hq_gates : ∀ q ∈ zeroFreePageSources G lt.O lt.A lt.P,
      8 * (((sourceGatesA lt.O q).toList.map (fun g => (⟨g, fun c => isCross c g⟩ : ColorRule V))).map ruleCount).sum =
        8 * 2 ^ Fintype.card V := by
    intro q hq
    have hqQ : q ∈ Q lt.O lt.P := (mem_zeroFreePageSources_iff.mp hq).1
    have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (lt.valid.P_pack.1 q (Q_subset _ _ hqQ))).1
    have hcard : (sourceGatesA lt.O q).card = 2 := by
      have hsum := blueCount_add_redCount (O := lt.O) hqG.card_eq
      have hr := (mem_Q_iff.mp hqQ).2
      unfold blueCount at hsum
      unfold sourceGatesA
      omega
    have hEach : ∀ r ∈ (sourceGatesA lt.O q).toList.map (fun g => (⟨g, fun c => isCross c g⟩ : ColorRule V)),
        8 * ruleCount r = 4 * 2 ^ Fintype.card V := by
      intro r hr
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact ruleCount_cross_edge (not_isDiag_of_mem_triEdges (Finset.mem_inter.mp (Finset.mem_toList.mp hg)).1)
    have hsum_L : ∀ L : List (ColorRule V),
        (∀ r ∈ L, 8 * ruleCount r = 4 * 2 ^ Fintype.card V) →
        8 * (L.map ruleCount).sum = 4 * L.length * 2 ^ Fintype.card V := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        rw [hL r (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem r hx))]
        ring
    rw [hsum_L _ hEach, List.length_map, Finset.length_toList, hcard]
  have hflat : ∀ (L : List (Finset V)),
      (∀ q ∈ L, 8 * (((sourceGatesA lt.O q).toList.map (fun g => (⟨g, fun c => isCross c g⟩ : ColorRule V))).map ruleCount).sum =
        8 * 2 ^ Fintype.card V) →
      8 * (((L.map (fun q => (sourceGatesA lt.O q).toList.map (fun g => (⟨g, fun c => isCross c g⟩ : ColorRule V)))).flatten).map ruleCount).sum =
        8 * L.length * 2 ^ Fintype.card V := by
    intro L hL
    induction L with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.length_cons, Nat.mul_add]
      rw [hL q (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem q hx))]
      ring
  unfold zeroFreePageGateRules
  rw [hflat _ (fun q hq => hq_gates q (Finset.mem_toList.mp hq)), Finset.length_toList]


/-- If a boundary triangle `T` avoids `firedEdges initRules c`, then its outer
gate `g` and blue edge `e` both cross `c`, and its outside-`E_init` red edge
`rho` is noncrossing. -/
theorem boundary_uncovered_parities [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V}
    (hT : IsBoundaryTri G O A P T) {g e rho : Sym2 V}
    (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges A \ packEdges O)
    (he : ∃ R_u ∈ unpairedRoots O A, e ∈ triEdges R_u)
    (hrho : rho ∉ E_init G O A (Q O P))
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G O A (Q O P)) c)) :
    isCross c g = true ∧ isCross c e = true ∧ isCross c rho = false := by
  obtain ⟨R_u, hRu, heRu⟩ := he
  have hgEinit : g ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg).1))
  have heEinit : e ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_packEdges_iff.mpr ⟨R_u, unpairedRoots_subset O A hRu, heRu⟩)))
  have hcg : isCross c g = true := by
    cases h : isCross c g
    · exfalso
      have hgT : g ∈ triEdges T := by rw [hET]; simp
      apply Finset.disjoint_left.mp huncov hgT
      refine mem_firedEdges_iff.mpr ⟨⟨g, fun c => !isCross c g⟩, ?_, by simp [h], rfl⟩
      rw [initRules, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hgEinit, rfl⟩)
    · rfl
  have hce : isCross c e = true := by
    cases h : isCross c e
    · exfalso
      have heT : e ∈ triEdges T := by rw [hET]; simp
      apply Finset.disjoint_left.mp huncov heT
      refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => !isCross c e⟩, ?_, by simp [h], rfl⟩
      rw [initRules, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heEinit, rfl⟩)
    · rfl
  have hcr : isCross c rho = false := by
    obtain ⟨x, hxT, hnc⟩ := exists_noncross_edge_of_tri hT.1.card_eq c
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · rw [hcg] at hnc; exact (Bool.false_ne_true hnc.symm).elim
    · rw [hce] at hnc; exact (Bool.false_ne_true hnc.symm).elim
    · exact hnc
  have _ := hrho
  exact ⟨hcg, hce, hcr⟩


theorem boundaryGroupRule_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A) :
    8 * ruleCount (boundaryGroupRule lt hR) = 4 * 2 ^ Fintype.card V := by
  have hspec := Classical.choose_spec (boundary_group_common_edge lt hR)
  unfold boundaryGroupRule
  dsimp only
  by_cases hmem : Classical.choose (boundary_group_common_edge lt hR) ∈
      E_init G lt.O lt.A (Q lt.O lt.P)
  · simp only [hmem, ↓reduceIte]
    exact ruleCount_cross_edge hspec.1
  · simp only [hmem, ↓reduceIte]
    exact ruleCount_noncross_edge hspec.1

theorem boundaryGroupRule_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A)
    {T : Finset V} (hT : T ∈ boundaryGroup G lt.O lt.A lt.P R)
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges T) (firedEdges [boundaryGroupRule lt hR] c) := by
  have hspec := Classical.choose_spec (boundary_group_common_edge lt hR)
  set c_R := Classical.choose (boundary_group_common_edge lt hR) with hc_R_def
  have hcT : c_R ∈ triEdges T := hspec.2 T hT
  have hTb : IsBoundaryTri G lt.O lt.A lt.P T := (mem_boundaryGroup_iff.mp hT).1
  obtain ⟨g, e, rho, hET, _, _, _, hg, he, _, hrho, _, _, hgEinit, heEinit, _, _⟩ := hTb.edges_props
  have ⟨hcg, hce, hcr⟩ := boundary_uncovered_parities hTb hET hg he hrho huncov
  intro hdisj
  apply Finset.disjoint_left.mp hdisj hcT
  refine mem_firedEdges_iff.mpr ⟨boundaryGroupRule lt hR, List.mem_singleton_self _, ?_, rfl⟩
  unfold boundaryGroupRule
  dsimp only
  rw [← hc_R_def]
  rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hcT
  by_cases hmem : c_R ∈ E_init G lt.O lt.A (Q lt.O lt.P)
  · simp only [hmem, ↓reduceIte]
    rcases hcT with rfl | rfl | rfl
    · exact hcg
    · exact hce
    · exact (hrho hmem).elim
  · simp only [hmem, ↓reduceIte]
    rcases hcT with rfl | rfl | rfl
    · exact (hmem hgEinit).elim
    · exact (hmem heEinit).elim
    · simp [hcr]

end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


theorem ordinaryBoundaryRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    {CL : Finset (Finset V)} (hCL : CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    {CR : Finset (Sym2 V)}
    (hCR : ∀ rho ∈ CR, rho ∈ G.edgeFinset ∧ rho ∉ E_init G lt.O lt.A (Q lt.O lt.P)) :
    8 * ((ordinaryBoundaryRules lt CL hCL CR).map ruleCount).sum =
      (4 * (CL.card + CR.card) + 4 * (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card) *
        2 ^ Fintype.card V := by
  have hsum4 : ∀ L : List (ColorRule V),
      (∀ r ∈ L, 8 * ruleCount r = 4 * 2 ^ Fintype.card V) →
      8 * (L.map ruleCount).sum = 4 * L.length * 2 ^ Fintype.card V := by
    intro L hL
    induction L with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      rw [hL r (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem r hx))]
      ring
  have hall : ∀ r ∈ ordinaryBoundaryRules lt CL hCL CR,
      8 * ruleCount r = 4 * 2 ^ Fintype.card V := by
    intro r hr
    rw [ordinaryBoundaryRules, List.mem_append, List.mem_append] at hr
    rcases hr with (h1 | h2) | h3
    · obtain ⟨R, _, rfl⟩ := List.mem_map.mp h1
      exact boundaryGroupRule_weight lt _
    · obtain ⟨rho, hrho, rfl⟩ := List.mem_map.mp h2
      exact ruleCount_noncross_edge (not_isDiag_of_mem_edgeFinset (hCR rho (Finset.mem_toList.mp hrho)).1)
    · obtain ⟨R, _, rfl⟩ := List.mem_map.mp h3
      exact boundaryGroupRule_weight lt _
  rw [hsum4 _ hall, ordinaryBoundaryRules, List.length_append, List.length_append,
    List.length_map, List.length_map, List.length_map,
    Finset.length_toList, Finset.length_toList, Finset.length_toList,
    Finset.card_attach, Finset.card_attach]
  ring

/-- `ordinaryBoundaryRules` covers every boundary triangle avoiding `initRules`
EXCEPT possibly set-aside boundary triangles at untouched positions `R ∉ CL`. -/
theorem ordinaryBoundaryRules_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    {CL : Finset (Finset V)} (hCL : CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    {CR : Finset (Sym2 V)}
    (hcov : IsBipCover (auxBipRel G lt.O lt.A lt.P) CL CR)
    {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    (hnot_exc : ¬ (IsSetAsideBoundary G lt.O lt.A lt.P T ∧ posOfBoundary lt.O lt.A T ∉ CL))
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges T) (firedEdges (ordinaryBoundaryRules lt CL hCL CR) c) := by
  let R := posOfBoundary lt.O lt.A T
  have hRp : R ∈ pairedRoots lt.O lt.A := (posOfBoundary_spec lt hT).1
  have hTg : T ∈ boundaryGroup G lt.O lt.A lt.P R := mem_boundaryGroup_iff.mpr ⟨hT, rfl⟩
  by_cases hRt : R ∈ touchedPairedRoots lt.O lt.A (Q lt.O lt.P)
  · have hhit := boundaryGroupRule_covers lt (touchedPairedRoots_subset _ _ _ hRt) hTg huncov
    rw [Finset.not_disjoint_iff] at hhit ⊢
    obtain ⟨e, heT, heF⟩ := hhit
    obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp heF
    rw [List.mem_singleton] at hr
    rw [hr] at heT hrf
    refine ⟨(boundaryGroupRule lt (touchedPairedRoots_subset _ _ _ hRt)).edge, heT,
      mem_firedEdges_iff.mpr ⟨boundaryGroupRule lt (touchedPairedRoots_subset _ _ _ hRt), ?_, hrf, rfl⟩⟩
    rw [ordinaryBoundaryRules, List.mem_append]
    right
    exact List.mem_map.mpr ⟨⟨R, hRt⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨R, hRt⟩), rfl⟩
  · have hRunt : R ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) := Finset.mem_sdiff.mpr ⟨hRp, hRt⟩
    by_cases hRCL : R ∈ CL
    · have hhit := boundaryGroupRule_covers lt (untouchedPairedRoots_subset _ _ _ (hCL hRCL)) hTg huncov
      rw [Finset.not_disjoint_iff] at hhit ⊢
      obtain ⟨e, heT, heF⟩ := hhit
      obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp heF
      rw [List.mem_singleton] at hr
      rw [hr] at heT hrf
      refine ⟨(boundaryGroupRule lt (untouchedPairedRoots_subset _ _ _ (hCL hRCL))).edge, heT,
        mem_firedEdges_iff.mpr ⟨boundaryGroupRule lt (untouchedPairedRoots_subset _ _ _ (hCL hRCL)),
          ?_, hrf, rfl⟩⟩
      rw [ordinaryBoundaryRules, List.mem_append, List.mem_append]
      left; left
      exact List.mem_map.mpr ⟨⟨R, hRCL⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨R, hRCL⟩), rfl⟩
    · have hnot_link : boundarySource lt.O lt.P T ∉ links lt.O lt.A (Q lt.O lt.P) := fun hl =>
        hnot_exc ⟨⟨hT, hRunt, hl⟩, hRCL⟩
      obtain ⟨g, e, rho, hET, _, _, _, hg, he, _, hrho, _, _, _, _, _, _⟩ := hT.edges_props
      have hRel : auxBipRel G lt.O lt.A lt.P R rho :=
        ⟨hRunt, T, mem_triFinset_iff.mpr hT.1, hT, rfl, by rw [hET]; simp, hrho, hnot_link⟩
      have hrhoCR : rho ∈ CR := (hcov R rho hRel).resolve_left hRCL
      have ⟨_, _, hcr⟩ := boundary_uncovered_parities hT hET hg he hrho huncov
      intro hdisj
      have hrhoT : rho ∈ triEdges T := by rw [hET]; simp
      apply Finset.disjoint_left.mp hdisj hrhoT
      refine mem_firedEdges_iff.mpr ⟨⟨rho, fun c => !isCross c rho⟩, ?_, by simp [hcr], rfl⟩
      rw [ordinaryBoundaryRules, List.mem_append, List.mem_append]
      left; right
      exact List.mem_map.mpr ⟨rho, Finset.mem_toList.mpr hrhoCR, rfl⟩


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ (mu : ℕ) (CL : Finset (Finset V)) (CR : Finset (Sym2 V))
      (ordRules : List (ColorRule V)),
      CL.card + CR.card = mu ∧
      CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) ∧
      tau G + lt.A.card + (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card + mu ≤ 3 * lt.O.card ∧
      8 * ((initRules G lt.O lt.A (Q lt.O lt.P)).map ruleCount).sum =
        4 * (3 * lt.O.card + 3 * lt.A.card + (Q lt.O lt.P).card) * 2 ^ Fintype.card V ∧
      8 * ((zeroFreePageGateRules G lt.O lt.A lt.P).map ruleCount).sum =
        8 * (zeroFreePageSources G lt.O lt.A lt.P).card * 2 ^ Fintype.card V ∧
      8 * (ordRules.map ruleCount).sum =
        (4 * mu + 4 * (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card) * 2 ^ Fintype.card V ∧
      3 * lt.O.card ≤ (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) (fun _ => false)).card ∧
      (∀ T : Finset V, G.IsNClique 3 T →
        ¬ (G.deleteEdges (packEdges lt.A : Set (Sym2 V))).IsNClique 3 T →
        ¬ (IsSetAsideBoundary G lt.O lt.A lt.P T ∧ posOfBoundary lt.O lt.A T ∉ CL) →
        ∀ c : V → Bool,
          ¬ Disjoint (triEdges T)
            (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
              zeroFreePageGateRules G lt.O lt.A lt.P ++ ordRules) c)) := by
  obtain ⟨M, CL, CR, hM, _, hcov, hcard, hCL, hCR⟩ := exists_konig_boundary_cover lt
  refine ⟨M.card, CL, CR, ordinaryBoundaryRules lt CL hCL CR, hcard, hCL,
    regional_bound_mu lt hM,
    initRules_weight lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack
      lt.valid.A_one_blue (lt.valid.P_pack.subset (Q_subset _ _)) (fun _ h => (mem_Q_iff.mp h).2),
    zeroFreePageGateRules_weight lt, ?_, ?_, ?_⟩
  · rw [ordinaryBoundaryRules_weight lt hCL hCR, hcard]
  · have hge := card_firedEdges_initRules_allFalse_ge (G := G) (A := lt.A) (Qs := Q lt.O lt.P)
      lt.valid.O_pack
    exact hge.1.trans hge.2
  · intro T hT hout hnot_exc c
    rcases outside_H_covered_or_boundary lt hT hout with hcov1 | hTb
    · intro hdisj
      exact hcov1 c (hdisj.mono_right (by
        simp only [firedEdges_append]
        exact Finset.subset_union_left))
    · by_cases hinit : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)
      · intro hdisj
        exact ordinaryBoundaryRules_covers lt hCL hcov hTb hnot_exc hinit
          (hdisj.mono_right (by rw [firedEdges_append]; exact Finset.subset_union_right))
      · intro hdisj
        exact hinit (hdisj.mono_right (by
          rw [firedEdges_append, firedEdges_append]
          exact Finset.subset_union_left.trans Finset.subset_union_left))
