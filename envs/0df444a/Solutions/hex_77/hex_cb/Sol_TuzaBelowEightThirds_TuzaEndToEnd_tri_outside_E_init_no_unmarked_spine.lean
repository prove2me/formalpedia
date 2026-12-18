-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tri_outside_E_init_no_unmarked_spine
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:40.055176+00:00
-- url     : https://prove2.me/submissions/65031504-0d05-4540-8cce-d3f465811fd9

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
import Theorems.hex_b0.hex_db.Thm_TuzaBelowEightThirds_TuzaEndToEnd_k4_avoid_edge_choice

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
    (lt : LexTriple G) {T : Finset V} (hT : G.IsNClique 3 T)
    (hnot_sub : ¬ triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P))
    (hno_unm : Disjoint (triEdges T) (unmarkedSpines G lt.O lt.A (Q lt.O lt.P))) :
    (∃ R_u ∈ unpairedRoots lt.O lt.A, ¬ Disjoint (triEdges T) (triEdges R_u)) ∧
    (∀ R ∈ designatedPositions G lt.O lt.A (Q lt.O lt.P),
      Disjoint (triEdges T)
        (triEdges R ∪ triEdges (outerPageOf lt.O lt.A R) ∪
          oppositeEdgeSet R (outerPageOf lt.O lt.A R))) ∧
    Disjoint (triEdges T) (allSpines lt.O lt.A) := by
  classical
  let O := lt.O
  let A := lt.A
  let Qs := Q lt.O lt.P
  have hO := lt.valid.O_pack
  have hA := lt.valid.A_pack
  have hAb := lt.valid.A_one_blue
  have hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card := fun _ h => lt.card_le_O_card h
  let desig := designatedPositions G O A Qs
  let ord := ordinaryPositions G O A Qs
  let unp := unpairedRoots O A
  -- Position domain edge set for R ∈ O.
  let posDom : Finset V → Finset (Sym2 V) := fun R =>
    if R ∈ desig then triEdges R ∪ triEdges (outerPageOf O A R) ∪ oppositeEdgeSet R (outerPageOf O A R)
    else if R ∈ ord then triEdges R ∪ triEdges (outerPageOf O A R)
    else triEdges R
  -- Step 1: T uses at most one edge from posDom R for every paired root R.
  have hT_le_one : ∀ R ∈ pairedRoots O A,
      (triEdges T ∩ (triEdges R ∪ triEdges (outerPageOf O A R) ∪
        oppositeEdgeSet R (outerPageOf O A R))).card ≤ 1 := by
    intro R hRp
    by_contra hgt
    have h1lt : 1 < (triEdges T ∩ (triEdges R ∪ triEdges (outerPageOf O A R) ∪
        oppositeEdgeSet R (outerPageOf O A R))).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp h1lt
    rw [Finset.mem_inter] at he₁ he₂
    -- Every endpoint of an edge in R ∪ A_R ∪ opposite lies in R ∪ A_R.
    have hend : ∀ e ∈ triEdges R ∪ triEdges (outerPageOf O A R) ∪
        oppositeEdgeSet R (outerPageOf O A R), ∀ w ∈ e, w ∈ R ∪ outerPageOf O A R := by
      intro e he w hw
      simp only [Finset.mem_union] at he ⊢
      rcases he with (heR | heA) | heOpp
      · exact Or.inl (mem_of_mem_edge_of_mem_triEdges heR hw)
      · exact Or.inr (mem_of_mem_edge_of_mem_triEdges heA hw)
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp heOpp
        rw [Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff] at hab
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact Or.inl hab.1.1
        · exact Or.inr hab.2.1
    -- Two distinct edges of triangle T cover all 3 vertices of T, so T ⊆ R ∪ A_R.
    have hT_sub_verts : T ⊆ R ∪ outerPageOf O A R := by
      obtain ⟨a, _, b, _, hab, rfl⟩ := mem_triEdges_iff.mp he₁.1
      obtain ⟨c, _, hac, hbc, hTeq, hETeq⟩ := tri_destruct_of_mem_triEdges hT.card_eq he₁.1
      have ha : a ∈ R ∪ outerPageOf O A R := hend _ he₁.2 a (by simp)
      have hb : b ∈ R ∪ outerPageOf O A R := hend _ he₁.2 b (by simp)
      have hc : c ∈ R ∪ outerPageOf O A R := by
        rw [hETeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₂
        rcases he₂.1 with h | h | h
        · exact (hene h.symm).elim
        · exact hend _ (h ▸ he₂.2) c (by simp)
        · exact hend _ (h ▸ he₂.2) c (by simp)
      intro w hw
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    -- Therefore every edge of T lies in E_init!
    apply hnot_sub
    intro e heT
    obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, _⟩ :=
      two_tris_sharing_edge_destruct
        (hO.1 R (pairedRoots_subset O A hRp)).card_eq
        (hA.1 _ (outerPageOf_mem hRp)).card_eq
        (outerPageOf_ne_root hO hAb hRp).symm
        (fun hd => outerPageOf_meets hRp hd.symm)
    obtain ⟨p, hpT, q, hqT, hpq, rfl⟩ := mem_triEdges_iff.mp heT
    have hp := hT_sub_verts hpT
    have hq := hT_sub_verts hqT
    rw [hAReq, hReq] at hp hq
    have hE_R_sub : triEdges R ⊆ E_init G O A Qs := fun e' he' =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_packEdges_iff.mpr ⟨R, pairedRoots_subset O A hRp, he'⟩)))
    have hE_A_sub : triEdges (outerPageOf O A R) ⊆ E_init G O A Qs := fun e' he' =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hRp, he'⟩)))
    have hOpp_in : s(z, x) ∈ G.edgeFinset → s(z, x) ∈ E_init G O A Qs := by
      intro hG
      by_cases h0 : s(z, x) ∈ E0 O A Qs
      · exact Finset.mem_union_left _ h0
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hG, h0⟩)
        refine Finset.mem_biUnion.mpr ⟨R, hRp, ?_⟩
        rw [hAReq, hReq, oppositeEdgeSet_triple huv huz hvz hux hvx hzx]
        exact Finset.mem_singleton_self _
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
      rcases hq with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals solve
      | exact (hpq rfl).elim
      | (apply hE_R_sub; rw [hReq]; refine mem_triEdges_mk_iff.mpr ⟨?_, ?_, hpq⟩ <;> simp)
      | (apply hE_A_sub; rw [hAReq]; refine mem_triEdges_mk_iff.mpr ⟨?_, ?_, hpq⟩ <;> simp)
      | exact hOpp_in (triEdges_subset_edgeFinset_of_isNClique hT heT)
      | (rw [Sym2.eq_swap]; exact hOpp_in (by rw [Sym2.eq_swap]; exact triEdges_subset_edgeFinset_of_isNClique hT heT))
  -- Step 2: Domains posDom R (R ∈ O) are pairwise edge-disjoint.
  have hdom_disj : (O : Set (Finset V)).Pairwise (fun R₁ R₂ => Disjoint (posDom R₁) (posDom R₂)) := by
    intro R₁ h1 R₂ h2 hne
    have h1O : R₁ ∈ O := Finset.mem_coe.mp h1
    have h2O : R₂ ∈ O := Finset.mem_coe.mp h2
    -- Helper: oppositeEdgeSet R (outerPageOf O A R) for R ∈ desig is a singleton in Phi (hence outside E0)
    -- and distinct R₁ ≠ R₂ in desig have distinct edges in Phi.
    have hdes_opp : ∀ R ∈ desig, ∃ e ∈ Phi G O A Qs,
        oppositeEdgeSet R (outerPageOf O A R) = {e} ∧ designatedPosOf G O A Qs e = R := by
      intro R hR
      obtain ⟨e, hePhi, hEq⟩ := Finset.mem_image.mp hR
      have ⟨hRp, heOpp⟩ := designatedPosOf_spec hePhi
      rw [hEq] at hRp heOpp
      obtain ⟨e₀, he₀eq, _⟩ := oppositeEdgeSet_card_one_of_paired hO hA hAb hRp
      rw [he₀eq, Finset.mem_singleton] at heOpp
      subst heOpp
      exact ⟨e, hePhi, he₀eq, hEq⟩
    have hdom_sub : ∀ R ∈ O, ∀ e ∈ posDom R,
        (e ∈ triEdges R) ∨
        (R ∈ pairedRoots O A ∧ e ∈ triEdges (outerPageOf O A R)) ∨
        (R ∈ desig ∧ e ∈ oppositeEdgeSet R (outerPageOf O A R) ∧ e ∈ Phi G O A Qs) := by
      intro R _ e he
      by_cases hd : R ∈ desig
      · simp only [posDom, hd, ↓reduceIte, Finset.mem_union] at he
        rcases he with (hR' | hAR') | hOpp'
        · exact Or.inl hR'
        · exact Or.inr (Or.inl ⟨designatedPositions_subset hd, hAR'⟩)
        · obtain ⟨e₀, he₀Phi, he₀eq, _⟩ := hdes_opp R hd
          rw [he₀eq, Finset.mem_singleton] at hOpp'
          subst hOpp'
          exact Or.inr (Or.inr ⟨hd, he₀eq ▸ Finset.mem_singleton_self _, he₀Phi⟩)
      · by_cases ho : R ∈ ord
        · simp only [posDom, hd, ho, ↓reduceIte, Finset.mem_union] at he
          rcases he with hR' | hAR'
          · exact Or.inl hR'
          · exact Or.inr (Or.inl ⟨(Finset.mem_sdiff.mp ho).1, hAR'⟩)
        · simp only [posDom, hd, ho, ↓reduceIte] at he
          exact Or.inl he
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases hdom_sub R₁ h1O e he1 with h1R | ⟨h1p, h1A⟩ | ⟨h1d, h1Opp, h1Phi⟩ <;>
      rcases hdom_sub R₂ h2O e he2 with h2R | ⟨h2p, h2A⟩ | ⟨h2d, h2Opp, h2Phi⟩
    · exact hne (owner_eq_of_mem_triEdges hO h1O h2O h1R h2R)
    · exact Finset.disjoint_left.mp (outerPageOf_disjoint_other_root hO hAb h2p h1O hne) h2A h1R
    · exact (Finset.mem_filter.mp h2Phi).2.2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges_iff.mpr ⟨R₁, h1O, h1R⟩)))
    · exact Finset.disjoint_left.mp (outerPageOf_disjoint_other_root hO hAb h1p h2O (Ne.symm hne)) h1A h2R
    · exact hne (outerPageOf_inj hO hAb h1p h2p
        (owner_eq_of_mem_triEdges hA (outerPageOf_mem h1p) (outerPageOf_mem h2p) h1A h2A))
    · exact (Finset.mem_filter.mp h2Phi).2.2
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem h1p, h1A⟩)))
    · exact (Finset.mem_filter.mp h1Phi).2.2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_packEdges_iff.mpr ⟨R₂, h2O, h2R⟩)))
    · exact (Finset.mem_filter.mp h1Phi).2.2
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem h2p, h2A⟩)))
    · obtain ⟨e₁, _, he₁eq, hdes₁⟩ := hdes_opp R₁ h1d
      obtain ⟨e₂, _, he₂eq, hdes₂⟩ := hdes_opp R₂ h2d
      rw [he₁eq, Finset.mem_singleton] at h1Opp
      rw [he₂eq, Finset.mem_singleton] at h2Opp
      have he12 : e₁ = e₂ := h1Opp.symm.trans h2Opp
      exact hne (hdes₁.symm.trans (he12 ▸ hdes₂))
  -- Step 3: Choose (fO R, fA R) for each R ∈ pairedRoots O A, and fO R = R for R ∈ unp.
  have hdes_choice : ∀ R ∈ desig,
      ∃ F_O F_A : Finset V,
        G.IsNClique 3 F_O ∧ G.IsNClique 3 F_A ∧
        triEdges F_O ⊆ posDom R ∧ triEdges F_A ⊆ posDom R ∧
        (triEdges F_A ∩ triEdges F_O).card = 1 ∧
        Disjoint (triEdges T) (triEdges F_O) ∧ Disjoint (triEdges T) (triEdges F_A) := by
    intro R hRd
    have hRp : R ∈ pairedRoots O A := designatedPositions_subset hRd
    obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, _⟩ :=
      two_tris_sharing_edge_destruct
        (hO.1 R (pairedRoots_subset O A hRp)).card_eq
        (hA.1 _ (outerPageOf_mem hRp)).card_eq
        (outerPageOf_ne_root hO hAb hRp).symm
        (fun hd => outerPageOf_meets hRp hd.symm)
    have hK6_eq : posDom R = {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} := by
      simp only [posDom, hRd, ↓reduceIte]
      rw [hAReq, hReq, triEdges_triple huv huz hvz, triEdges_triple huv hux hvx,
        oppositeEdgeSet_triple huv huz hvz hux hvx hzx]
      ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hle1 : (triEdges T ∩ ({s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} : Finset (Sym2 V))).card ≤ 1 := by
      have h := hT_le_one R hRp
      have hdom : triEdges R ∪ triEdges (outerPageOf O A R) ∪ oppositeEdgeSet R (outerPageOf O A R) = posDom R := by
        simp [posDom, hRd]
      rwa [hdom, hK6_eq] at h
    have hzxG : s(z, x) ∈ G.edgeSet := by
      obtain ⟨e, hePhi, hEq⟩ := Finset.mem_image.mp hRd
      have ⟨_, heOpp⟩ := designatedPosOf_spec hePhi
      rw [hEq, hAReq, hReq, oppositeEdgeSet_triple huv huz hvz hux hvx hzx,
        Finset.mem_singleton] at heOpp
      rw [← heOpp]
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hePhi).2.1
    obtain ⟨F_O, F_A, hFO, hFA, hsubO, hsubA, hinter1, hdO, hdA⟩ :=
      k4_avoid_edge_choice huv huz hvz hux hvx hzx
        (hReq ▸ hO.1 R (pairedRoots_subset O A hRp))
        (hAReq ▸ hA.1 _ (outerPageOf_mem hRp)) hzxG hle1
    exact ⟨F_O, F_A, hFO, hFA, hK6_eq.symm ▸ hsubO, hK6_eq.symm ▸ hsubA, hinter1, hdO, hdA⟩
  have hord_choice : ∀ R ∈ ord,
      ∃ F_O F_A : Finset V,
        G.IsNClique 3 F_O ∧ G.IsNClique 3 F_A ∧
        triEdges F_O ⊆ posDom R ∧ triEdges F_A ⊆ posDom R ∧
        (triEdges F_A ∩ triEdges F_O).card = 1 ∧
        Disjoint (triEdges T) (triEdges F_O) := by
    intro R hRo
    have hRp : R ∈ pairedRoots O A := (Finset.mem_sdiff.mp hRo).1
    have hnotd : R ∉ desig := (Finset.mem_sdiff.mp hRo).2
    have hdom_eq : posDom R = triEdges R ∪ triEdges (outerPageOf O A R) := by
      simp [posDom, hnotd, hRo]
    have hsp_disj : Disjoint (triEdges T) (spineEdgeSet O A R) :=
      hno_unm.mono_right (fun e he => Finset.mem_biUnion.mpr ⟨R, hRo, he⟩)
    have hcard_sp : (triEdges (outerPageOf O A R) ∩ triEdges R).card = 1 := by
      rw [Finset.inter_comm]
      rw [← spineEdgeSet, spineEdgeSet_eq_singleton hO hA hAb hRp, Finset.card_singleton]
    by_cases hdR : Disjoint (triEdges T) (triEdges R)
    · refine ⟨R, outerPageOf O A R, hO.1 R (pairedRoots_subset O A hRp),
        hA.1 _ (outerPageOf_mem hRp), hdom_eq.symm ▸ Finset.subset_union_left,
        hdom_eq.symm ▸ Finset.subset_union_right, hcard_sp, hdR⟩
    · -- T meets R, so since T avoids spine and uses ≤ 1 edge in posDom R, T must avoid outerPageOf O A R!
      have hdAR : Disjoint (triEdges T) (triEdges (outerPageOf O A R)) := by
        by_contra hmeetA
        rw [Finset.not_disjoint_iff] at hdR hmeetA
        obtain ⟨e₁, he₁T, he₁R⟩ := hdR
        obtain ⟨e₂, he₂T, he₂A⟩ := hmeetA
        have hene : e₁ ≠ e₂ := by
          intro hEq; subst hEq
          exact Finset.disjoint_left.mp hsp_disj he₁T (Finset.mem_inter.mpr ⟨he₁R, he₂A⟩)
        have hsub2 : ({e₁, e₂} : Finset (Sym2 V)) ⊆
            triEdges T ∩ (triEdges R ∪ triEdges (outerPageOf O A R) ∪
              oppositeEdgeSet R (outerPageOf O A R)) := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨he₁T, Finset.mem_union_left _ (Finset.mem_union_left _ he₁R)⟩
          · exact Finset.mem_inter.mpr ⟨he₂T, Finset.mem_union_left _ (Finset.mem_union_right _ he₂A)⟩
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hene] at hc
        have hle := hT_le_one R hRp
        omega
      refine ⟨outerPageOf O A R, R, hA.1 _ (outerPageOf_mem hRp),
        hO.1 R (pairedRoots_subset O A hRp), hdom_eq.symm ▸ Finset.subset_union_right,
        hdom_eq.symm ▸ Finset.subset_union_left, by rw [Finset.inter_comm]; exact hcard_sp, hdAR⟩
  -- Define O' and A' from these choices.
  let fO : Finset V → Finset V := fun R =>
    if h1 : R ∈ desig then Classical.choose (hdes_choice R h1)
    else if h2 : R ∈ ord then Classical.choose (hord_choice R h2)
    else R
  let fA : Finset V → Finset V := fun R =>
    if h1 : R ∈ desig then Classical.choose (Classical.choose_spec (hdes_choice R h1))
    else if h2 : R ∈ ord then Classical.choose (Classical.choose_spec (hord_choice R h2))
    else ∅
  have hfO_spec : ∀ R ∈ O, G.IsNClique 3 (fO R) ∧ triEdges (fO R) ⊆ posDom R ∧
      (R ∈ pairedRoots O A → Disjoint (triEdges T) (triEdges (fO R))) := by
    intro R hRO
    by_cases h1 : R ∈ desig
    · have hs := Classical.choose_spec (Classical.choose_spec (hdes_choice R h1))
      simp only [fO, h1, ↓reduceDIte]
      exact ⟨hs.1, hs.2.2.1, fun _ => hs.2.2.2.2.2.1⟩
    · by_cases h2 : R ∈ ord
      · have hs := Classical.choose_spec (Classical.choose_spec (hord_choice R h2))
        simp only [fO, h1, h2, ↓reduceDIte]
        exact ⟨hs.1, hs.2.2.1, fun _ => hs.2.2.2.2.2⟩
      · simp only [fO, posDom, h1, h2, ↓reduceDIte, ↓reduceIte]
        refine ⟨hO.1 R hRO, Subset.rfl, fun hRp => (h2 (Finset.mem_sdiff.mpr ⟨hRp, h1⟩)).elim⟩
  have hfA_spec : ∀ R ∈ pairedRoots O A, G.IsNClique 3 (fA R) ∧ triEdges (fA R) ⊆ posDom R ∧
      (triEdges (fA R) ∩ triEdges (fO R)).card = 1 ∧
      (R ∈ desig → Disjoint (triEdges T) (triEdges (fA R))) := by
    intro R hRp
    by_cases h1 : R ∈ desig
    · have hs := Classical.choose_spec (Classical.choose_spec (hdes_choice R h1))
      simp only [fA, fO, h1, ↓reduceDIte]
      exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun _ => hs.2.2.2.2.2.2⟩
    · have h2 : R ∈ ord := Finset.mem_sdiff.mpr ⟨hRp, h1⟩
      have hs := Classical.choose_spec (Classical.choose_spec (hord_choice R h2))
      simp only [fA, fO, h1, h2, ↓reduceDIte]
      exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun hd => hd.elim⟩
  let O' : Finset (Finset V) := O.image fO
  let A' : Finset (Finset V) := (pairedRoots O A).image fA
  have hfO_inj : Set.InjOn fO (O : Set (Finset V)) := by
    intro R₁ h1 R₂ h2 hEq
    by_contra hne
    obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (hfO_spec R₁ h1).1.card_eq
    exact Finset.disjoint_left.mp (hdom_disj h1 h2 hne)
      ((hfO_spec R₁ h1).2.1 he) ((hfO_spec R₂ h2).2.1 (hEq ▸ he))
  have hfA_inj : Set.InjOn fA (pairedRoots O A : Set (Finset V)) := by
    intro R₁ h1 R₂ h2 hEq
    by_contra hne
    obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (hfA_spec R₁ h1).1.card_eq
    exact Finset.disjoint_left.mp
      (hdom_disj (pairedRoots_subset O A h1) (pairedRoots_subset O A h2) hne)
      ((hfA_spec R₁ h1).2.1 he) ((hfA_spec R₂ h2).2.1 (hEq ▸ he))
  have hO'_pack : IsTrianglePacking G O' := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨R, hRO, rfl⟩ := Finset.mem_image.mp hS
      exact (hfO_spec R hRO).1
    · intro S₁ h1 S₂ h2 hne
      obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
      have hRne : R₁ ≠ R₂ := fun h => hne (h ▸ rfl)
      exact (hdom_disj hR₁ hR₂ hRne).mono (hfO_spec R₁ hR₁).2.1 (hfO_spec R₂ hR₂).2.1
  have hO'_card : O'.card = O.card := Finset.card_image_of_injOn hfO_inj
  have hA'_pack : IsTrianglePacking G A' := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨R, hRp, rfl⟩ := Finset.mem_image.mp hS
      exact (hfA_spec R hRp).1
    · intro S₁ h1 S₂ h2 hne
      obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
      have hRne : R₁ ≠ R₂ := fun h => hne (h ▸ rfl)
      exact (hdom_disj (pairedRoots_subset O A hR₁) (pairedRoots_subset O A hR₂) hRne).mono
        (hfA_spec R₁ hR₁).2.1 (hfA_spec R₂ hR₂).2.1
  have hA'_card : A'.card = A.card := by
    rw [Finset.card_image_of_injOn hfA_inj, card_pairedRoots_eq hO hO_max hA hAb]
  have hA'_blue : ∀ S ∈ A', blueCount O' S = 1 := by
    intro S hS
    obtain ⟨R, hRp, rfl⟩ := Finset.mem_image.mp hS
    have hEq_inter : triEdges (fA R) ∩ packEdges O' = triEdges (fA R) ∩ triEdges (fO R) := by
      ext e
      simp only [Finset.mem_inter, mem_packEdges_iff, O', Finset.mem_image]
      constructor
      · rintro ⟨heA, _, ⟨R', hR'O, rfl⟩, heO'⟩
        by_cases hEq : R' = R
        · exact ⟨heA, hEq ▸ heO'⟩
        · exact (Finset.disjoint_left.mp
            (hdom_disj (pairedRoots_subset O A hRp) hR'O (Ne.symm hEq))
            ((hfA_spec R hRp).2.1 heA) ((hfO_spec R' hR'O).2.1 heO')).elim
      · rintro ⟨heA, heO⟩
        exact ⟨heA, fO R, ⟨R, pairedRoots_subset O A hRp, rfl⟩, heO⟩
    unfold blueCount
    rw [hEq_inter]
    exact (hfA_spec R hRp).2.2.1
  -- Step 4: Since O' is maximum, T meets O', so T meets some unpaired root R_u.
  have hT_meets_unp : ∃ R_u ∈ unp, ¬ Disjoint (triEdges T) (triEdges R_u) := by
    have hmeetO' : ¬ Disjoint (triEdges T) (packEdges O') := by
      intro hdisj
      have hO'ins : IsTrianglePacking G (insert T O') := hO'_pack.insert hT hdisj
      have hnotmem : T ∉ O' := notMem_of_disjoint_packEdges hT.card_eq hdisj
      have hle := hO_max _ hO'ins
      rw [Finset.card_insert_of_notMem hnotmem, hO'_card] at hle
      omega
    rw [Finset.not_disjoint_iff] at hmeetO'
    obtain ⟨e, heT, heO'⟩ := hmeetO'
    obtain ⟨S, hSO', heS⟩ := mem_packEdges_iff.mp heO'
    obtain ⟨R, hRO, rfl⟩ := Finset.mem_image.mp hSO'
    by_cases hRp : R ∈ pairedRoots O A
    · exact (Finset.disjoint_left.mp ((hfO_spec R hRO).2.2 hRp) heT heS).elim
    · have hRunp : R ∈ unp := Finset.mem_sdiff.mpr ⟨hRO, hRp⟩
      have hnotd : R ∉ desig := fun hd => hRp (designatedPositions_subset hd)
      have hnoto : R ∉ ord := fun ho => hRp (Finset.mem_sdiff.mp ho).1
      have hfOR : fO R = R := by simp [fO, hnotd, hnoto]
      exact ⟨R, hRunp, fun hd => Finset.disjoint_left.mp hd heT (hfOR ▸ heS)⟩
  -- Step 5: T avoids every designated position domain!
  have hT_disj_desig : ∀ R ∈ desig,
      Disjoint (triEdges T)
        (triEdges R ∪ triEdges (outerPageOf O A R) ∪ oppositeEdgeSet R (outerPageOf O A R)) := by
    intro R hRd
    by_contra hmeet
    have hdomR : posDom R =
        triEdges R ∪ triEdges (outerPageOf O A R) ∪ oppositeEdgeSet R (outerPageOf O A R) := by
      simp [posDom, hRd]
    rw [Finset.not_disjoint_iff] at hmeet
    obtain ⟨e_d, he_dT, he_dDom⟩ := hmeet
    rw [← hdomR] at he_dDom
    obtain ⟨R_u, hRu, hmeet_u⟩ := hT_meets_unp
    rw [Finset.not_disjoint_iff] at hmeet_u
    obtain ⟨e_u, he_uT, he_uRu⟩ := hmeet_u
    have he_uDom : e_u ∈ posDom R_u := by
      have hnotd : R_u ∉ desig := fun hd => (Finset.mem_sdiff.mp hRu).2 (designatedPositions_subset hd)
      have hnoto : R_u ∉ ord := fun ho => (Finset.mem_sdiff.mp hRu).2 (Finset.mem_sdiff.mp ho).1
      simpa [posDom, hnotd, hnoto] using he_uRu
    have hex_out : ∃ e_out ∈ triEdges T, e_out ∉ E_init G O A Qs := by
      by_contra hall
      push Not at hall
      exact hnot_sub hall
    obtain ⟨e_out, he_outT, he_outNot⟩ := hex_out
    -- Every domain posDom R' (R' ∈ O) is contained in E_init!
    have hposDom_sub_Einit : ∀ R' ∈ O, posDom R' ⊆ E_init G O A Qs := by
      intro R' hR'O e he
      by_cases h1 : R' ∈ desig
      · simp only [posDom, h1, ↓reduceIte, Finset.mem_union] at he
        rcases he with (heR | heA) | heOpp
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_packEdges_iff.mpr ⟨R', hR'O, heR⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem (designatedPositions_subset h1), heA⟩)))
        · obtain ⟨e0, he0Phi, hEq0⟩ := Finset.mem_image.mp h1
          have ⟨hR'p, he0Opp⟩ := designatedPosOf_spec he0Phi
          rw [hEq0] at hR'p he0Opp
          obtain ⟨e1, he1eq, _⟩ := oppositeEdgeSet_card_one_of_paired hO hA hAb hR'p
          rw [he1eq, Finset.mem_singleton] at he0Opp heOpp
          rw [heOpp, ← he0Opp]
          exact Finset.mem_union_right _ he0Phi
      · by_cases h2 : R' ∈ ord
        · simp only [posDom, h1, h2, ↓reduceIte, Finset.mem_union] at he
          rcases he with heR | heA
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (mem_packEdges_iff.mpr ⟨R', hR'O, heR⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem (Finset.mem_sdiff.mp h2).1, heA⟩)))
        · simp only [posDom, h1, h2, ↓reduceIte] at he
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_packEdges_iff.mpr ⟨R', hR'O, he⟩)))
    have hRO : R ∈ O := pairedRoots_subset O A (designatedPositions_subset hRd)
    have hRuO : R_u ∈ O := unpairedRoots_subset O A hRu
    have hRneRu : R ≠ R_u := fun h => (Finset.mem_sdiff.mp hRu).2 (h ▸ designatedPositions_subset hRd)
    -- The three edges e_d, e_u, e_out are pairwise distinct, so triEdges T = {e_d, e_u, e_out}!
    have hed_ne_eu : e_d ≠ e_u := fun h =>
      Finset.disjoint_left.mp (hdom_disj hRO hRuO hRneRu) he_dDom (h ▸ he_uDom)
    have hed_ne_eout : e_d ≠ e_out := fun h => he_outNot (h ▸ hposDom_sub_Einit R hRO he_dDom)
    have heu_ne_eout : e_u ≠ e_out := fun h => he_outNot (h ▸ hposDom_sub_Einit R_u hRuO he_uDom)
    have hET : triEdges T = {e_d, e_u, e_out} := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        by_contra hnot
        have hsub4 : ({e_d, e_u, e_out} : Finset (Sym2 V)) ⊆ triEdges T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({e_d, e_u, e_out} : Finset (Sym2 V)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [heu_ne_eout]
          · simp [hed_ne_eu, hed_ne_eout]
        have h4 : (insert e ({e_d, e_u, e_out} : Finset (Sym2 V))).card ≤ (triEdges T).card :=
          Finset.card_le_card (Finset.insert_subset he hsub4)
        rw [Finset.card_insert_of_notMem hnot, hcard3, card_triEdges_of_card_three hT.card_eq] at h4
        omega
      · rw [card_triEdges_of_card_three hT.card_eq]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [heu_ne_eout]
        · simp [hed_ne_eu, hed_ne_eout]
    -- Show T is disjoint from packEdges A' and has blueCount O' T = 1!
    have hT_disj_A' : Disjoint (triEdges T) (packEdges A') := by
      rw [hET, Finset.disjoint_left]
      intro e he heA'
      obtain ⟨S, hSA', heS⟩ := mem_packEdges_iff.mp heA'
      obtain ⟨R', hR'p, rfl⟩ := Finset.mem_image.mp hSA'
      have hR'O : R' ∈ O := pairedRoots_subset O A hR'p
      have heDom' : e ∈ posDom R' := (hfA_spec R' hR'p).2.1 heS
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · by_cases hEq : R' = R
        · subst hEq
          exact Finset.disjoint_left.mp ((hfA_spec R' hR'p).2.2.2 hRd) he_dT heS
        · exact Finset.disjoint_left.mp (hdom_disj hR'O hRO hEq) heDom' he_dDom
      · have hne' : R' ≠ R_u := fun h => (Finset.mem_sdiff.mp hRu).2 (h ▸ hR'p)
        exact Finset.disjoint_left.mp (hdom_disj hR'O hRuO hne') heDom' he_uDom
      · exact he_outNot (hposDom_sub_Einit R' hR'O heDom')
    have hT_blue_O' : blueCount O' T = 1 := by
      have hEq_inter : triEdges T ∩ packEdges O' = {e_u} := by
        ext e
        rw [hET]
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_packEdges_iff,
          O', Finset.mem_image]
        constructor
        · rintro ⟨he_cases, _, ⟨R', hR'O, rfl⟩, heO'⟩
          rcases he_cases with rfl | rfl | rfl
          · have heDom' : e ∈ posDom R' := (hfO_spec R' hR'O).2.1 heO'
            by_cases hEq : R' = R
            · subst hEq
              exact (Finset.disjoint_left.mp ((hfO_spec R' hR'O).2.2 (designatedPositions_subset hRd))
                he_dT heO').elim
            · exact (Finset.disjoint_left.mp (hdom_disj hR'O hRO hEq) heDom' he_dDom).elim
          · rfl
          · exact (he_outNot (hposDom_sub_Einit R' hR'O ((hfO_spec R' hR'O).2.1 heO'))).elim
        · rintro rfl
          have hnotd : R_u ∉ desig := fun hd => (Finset.mem_sdiff.mp hRu).2 (designatedPositions_subset hd)
          have hnoto : R_u ∉ ord := fun ho => (Finset.mem_sdiff.mp hRu).2 (Finset.mem_sdiff.mp ho).1
          have hfORu : fO R_u = R_u := by simp [fO, hnotd, hnoto]
          exact ⟨Or.inr (Or.inl rfl), R_u, ⟨R_u, hRuO, hfORu⟩, he_uRu⟩
      unfold blueCount
      rw [hEq_inter, Finset.card_singleton]
    have hA'ins : IsTrianglePacking G (insert T A') := hA'_pack.insert hT hT_disj_A'
    have hA'ins_b : ∀ S ∈ insert T A', blueCount O' S = 1 := by
      intro S hS
      rw [Finset.mem_insert] at hS
      rcases hS with rfl | hSA'
      · exact hT_blue_O'
      · exact hA'_blue S hSA'
    have hT_notA' : T ∉ A' := notMem_of_disjoint_packEdges hT.card_eq hT_disj_A'
    have hle := lt.max_A_of_O hO'_pack hO'_card hA'ins hA'ins_b
    rw [Finset.card_insert_of_notMem hT_notA', hA'_card] at hle
    change A.card + 1 ≤ A.card at hle
    omega
  -- Step 6: Combine unmarked spine avoidance with designated domain avoidance -> avoids all spines!
  have hT_disj_allSpines : Disjoint (triEdges T) (allSpines O A) := by
    rw [Finset.disjoint_left]
    intro e heT heSp
    obtain ⟨R, hRp, heR⟩ := Finset.mem_biUnion.mp heSp
    by_cases hRd : R ∈ desig
    · exact Finset.disjoint_left.mp (hT_disj_desig R hRd) heT
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp heR).1))
    · have hRo : R ∈ ord := Finset.mem_sdiff.mpr ⟨hRp, hRd⟩
      exact Finset.disjoint_left.mp hno_unm heT (Finset.mem_biUnion.mpr ⟨R, hRo, heR⟩)
  exact ⟨hT_meets_unp, hT_disj_desig, hT_disj_allSpines⟩
