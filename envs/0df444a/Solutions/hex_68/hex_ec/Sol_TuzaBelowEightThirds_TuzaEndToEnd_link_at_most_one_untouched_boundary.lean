-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.link_at_most_one_untouched_boundary
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.893237+00:00
-- url     : https://prove2.me/submissions/0ee0f8e7-7ecc-464e-a7fd-20f767ea39fe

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
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


/-- Every 1-red triangle `q` (with `redCount O q = 1`) meets exactly two
distinct roots of `O` on its two blue edges. -/
theorem source_meets_exact_two_roots {G : SimpleGraph V} {O : Finset (Finset V)}
    (hO : IsTrianglePacking G O) {q : Finset V} (hq : q.card = 3) (hred : redCount O q = 1) :
    ∃ R₁ ∈ O, ∃ R₂ ∈ O, R₁ ≠ R₂ ∧
      ¬ Disjoint (triEdges q) (triEdges R₁) ∧
      ¬ Disjoint (triEdges q) (triEdges R₂) ∧
      ∀ R ∈ O, ¬ Disjoint (triEdges q) (triEdges R) → R = R₁ ∨ R = R₂ := by
  have hblue : blueCount O q = 2 := by
    have := blueCount_add_redCount (O := O) hq
    omega
  obtain ⟨e₁, e₂, hene, heq⟩ := Finset.card_eq_two.mp hblue
  have he1 : e₁ ∈ triEdges q ∩ packEdges O := heq ▸ Finset.mem_insert_self e₁ _
  have he2 : e₂ ∈ triEdges q ∩ packEdges O :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  rw [Finset.mem_inter] at he1 he2
  obtain ⟨R₁, ⟨hR₁O, he1R₁⟩, hR₁u⟩ := exists_unique_owner_of_mem_packEdges hO he1.2
  obtain ⟨R₂, ⟨hR₂O, he2R₂⟩, hR₂u⟩ := exists_unique_owner_of_mem_packEdges hO he2.2
  have hRne : R₁ ≠ R₂ := by
    intro hEq
    subst hEq
    have hqeq : q = R₁ :=
      eq_of_two_edges_in_tri hq (hO.1 R₁ hR₁O).card_eq hene he1.1 he2.1 he1R₁ he2R₂
    have h0 := redCount_of_mem (hqeq ▸ hR₁O)
    omega
  refine ⟨R₁, hR₁O, R₂, hR₂O, hRne,
    fun hd => Finset.disjoint_left.mp hd he1.1 he1R₁,
    fun hd => Finset.disjoint_left.mp hd he2.1 he2R₂, ?_⟩
  intro R hRO hmeet
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, heq', heR⟩ := hmeet
  have he_in : e ∈ triEdges q ∩ packEdges O :=
    Finset.mem_inter.mpr ⟨heq', mem_packEdges_iff.mpr ⟨R, hRO, heR⟩⟩
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at he_in
  rcases he_in with rfl | rfl
  · exact Or.inl (hR₁u R ⟨hRO, heR⟩)
  · exact Or.inr (hR₂u R ⟨hRO, heR⟩)

end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


/-- Every source touching a paired root `R` has a unique other root, which is unpaired. -/
theorem source_exists_unique_unpaired_root {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {q R : Finset V} (hq : q ∈ Qs) (hR : R ∈ pairedRoots O A)
    (hm : ¬ Disjoint (triEdges q) (triEdges R)) :
    ∃! R_u, R_u ∈ unpairedRoots O A ∧ ¬ Disjoint (triEdges q) (triEdges R_u) := by
  have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).1
  obtain ⟨S₁, hS₁, S₂, hS₂, hSne, hm₁, hm₂, hall⟩ :=
    source_meets_exact_two_roots hO hqG.card_eq (hQr q hq)
  rcases hall R (pairedRoots_subset O A hR) hm with rfl | rfl
  · have hS₂_unp : S₂ ∈ unpairedRoots O A := by
      rw [unpairedRoots, Finset.mem_sdiff]
      refine ⟨hS₂, fun hS₂p => hSne (source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr
        hq hR hS₂p hm hm₂)⟩
    refine ⟨S₂, ⟨hS₂_unp, hm₂⟩, ?_⟩
    rintro R' ⟨hR'u, hm'⟩
    rcases hall R' (unpairedRoots_subset O A hR'u) hm' with rfl | rfl
    · exact ((Finset.mem_sdiff.mp hR'u).2 hR).elim
    · rfl
  · have hS₁_unp : S₁ ∈ unpairedRoots O A := by
      rw [unpairedRoots, Finset.mem_sdiff]
      refine ⟨hS₁, fun hS₁p => hSne.symm (source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr
        hq hR hS₁p hm hm₁)⟩
    refine ⟨S₁, ⟨hS₁_unp, hm₁⟩, ?_⟩
    rintro R' ⟨hR'u, hm'⟩
    rcases hall R' (unpairedRoots_subset O A hR'u) hm' with rfl | rfl
    · rfl
    · exact ((Finset.mem_sdiff.mp hR'u).2 hR).elim


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


theorem IsFreePageA.redCount_eq_one {G : SimpleGraph V} {O A P : Finset (Finset V)}
    {q F : Finset V} (hF : IsFreePageA G O A P q F) : redCount O F = 1 := by
  obtain ⟨e, _, heRed, heF, hother⟩ := hF.2
  have hEq : triEdges F \ packEdges O = {e} := by
    ext e'
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨he'F, he'Red⟩
      by_contra hne
      exact he'Red (hother e' he'F hne).1
    · rintro rfl
      exact ⟨heF, heRed⟩
  unfold redCount
  rw [hEq, Finset.card_singleton]


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


/-- Consequence 1 (Appendix A line 624): distinct untouched positions cannot
share the same boundary source `boundarySource lt.O lt.P T`. -/
theorem distinct_untouched_positions_distinct_sources [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T₁ T₂ : Finset V}
    (hT₁ : IsBoundaryTri G lt.O lt.A lt.P T₁) (hT₂ : IsBoundaryTri G lt.O lt.A lt.P T₂)
    (hR₁ : posOfBoundary lt.O lt.A T₁ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hR₂ : posOfBoundary lt.O lt.A T₂ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hRne : posOfBoundary lt.O lt.A T₁ ≠ posOfBoundary lt.O lt.A T₂) :
    boundarySource lt.O lt.P T₁ ≠ boundarySource lt.O lt.P T₂ := by
  intro hEq
  have ⟨_, _, ⟨F, hF⟩, _, hF1⟩ := untouched_boundary_source_and_free_page lt hT₁ hR₁
  have ⟨_, _, _, _, hF2⟩ := untouched_boundary_source_and_free_page lt hT₂ hR₂
  have hm1 : ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T₁)) := hF1 F hF
  have hm2 : ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T₂)) := hF2 F (hEq ▸ hF)
  have hF_pack : IsTrianglePacking (G.deleteEdges (packEdges lt.A : Set (Sym2 V))) {F} :=
    isTrianglePacking_singleton hF.1
  have hF_red : ∀ x ∈ ({F} : Finset (Finset V)), redCount lt.O x = 1 := fun x hx => by
    rw [Finset.mem_singleton.mp hx]; exact hF.redCount_eq_one
  exact hRne (source_meets_at_most_one_paired_root lt.valid.O_pack
    (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
    hF_pack hF_red (Finset.mem_singleton_self F)
    (untouchedPairedRoots_subset _ _ _ hR₁) (untouchedPairedRoots_subset _ _ _ hR₂) hm1 hm2)


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T₁ T₂ : Finset V}
    (hT₁ : IsBoundaryTri G lt.O lt.A lt.P T₁) (hT₂ : IsBoundaryTri G lt.O lt.A lt.P T₂)
    (hR₁ : posOfBoundary lt.O lt.A T₁ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hR₂ : posOfBoundary lt.O lt.A T₂ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hsrc_eq : boundarySource lt.O lt.P T₁ = boundarySource lt.O lt.P T₂)
    (hlink : boundarySource lt.O lt.P T₁ ∈ links lt.O lt.A (Q lt.O lt.P)) :
    T₁ = T₂ := by
  by_contra hTne
  -- Step 1: By Consequence 1, T₁ and T₂ belong to the SAME untouched position R!
  have hReq_pos : posOfBoundary lt.O lt.A T₁ = posOfBoundary lt.O lt.A T₂ := by
    by_contra hRne
    exact distinct_untouched_positions_distinct_sources lt hT₁ hT₂ hR₁ hR₂ hRne hsrc_eq
  let R := posOfBoundary lt.O lt.A T₁
  have hRp : R ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hR₁
  let A_R := outerPageOf lt.O lt.A R
  have hAR : A_R ∈ lt.A := outerPageOf_mem hRp
  let q := boundarySource lt.O lt.P T₁
  have ⟨hqQ, hT₁q, ⟨F, hF⟩, _, hFR⟩ := untouched_boundary_source_and_free_page lt hT₁ hR₁
  have hT₂q : ¬ Disjoint (triEdges T₂) (triEdges q) := by
    change ¬ Disjoint (triEdges T₂) (triEdges (boundarySource lt.O lt.P T₁))
    rw [hsrc_eq]
    exact (untouched_boundary_source_and_free_page lt hT₂ hR₂).2.1
  -- Step 2: q is a link, so q has a UNIQUE blue edge e on an unpaired root!
  obtain ⟨g₁, e₁, rho₁, hET₁, hge₁, _, _, hg₁, ⟨Ru₁, hRu₁, he₁Ru₁⟩, _, hrho₁, he₁O, _, _, _, _, _⟩ :=
    hT₁.edges_props
  obtain ⟨g₂, e₂, rho₂, hET₂, hge₂, _, _, hg₂, ⟨Ru₂, hRu₂, he₂Ru₂⟩, _, hrho₂, he₂O, _, _, _, _, _⟩ :=
    hT₂.edges_props
  have he₁_in_q : e₁ ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET₁ hg₁ hrho₁ hqQ).mp hT₁q
  have he₂_in_q : e₂ ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET₂ hg₂ hrho₂ hqQ).mp hT₂q
  have he_eq : e₁ = e₂ := by
    obtain ⟨R_q, hRqp, hm_qRq⟩ := (mem_links_iff.mp hlink).2
    have hq_unp := source_exists_unique_unpaired_root lt.valid.O_pack
      (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
      (lt.valid.P_pack.subset (Q_subset _ _)) (fun _ h => (mem_Q_iff.mp h).2) hqQ hRqp hm_qRq
    obtain ⟨Ru_q, _, hRu_uniq⟩ := hq_unp
    have hRu1_eq : Ru₁ = Ru_q := hRu_uniq Ru₁ ⟨hRu₁, fun hd => Finset.disjoint_left.mp hd he₁_in_q he₁Ru₁⟩
    have hRu2_eq : Ru₂ = Ru_q := hRu_uniq Ru₂ ⟨hRu₂, fun hd => Finset.disjoint_left.mp hd he₂_in_q he₂Ru₂⟩
    have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (lt.valid.P_pack.1 q (Q_subset _ _ hqQ))).1
    have hq_ne_Ru : q ≠ Ru_q := by
      intro hEq; have hr : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
      rw [hEq] at hr; have h0 := redCount_of_mem (unpairedRoots_subset _ _ (hRu1_eq ▸ hRu₁)); omega
    by_contra hene
    exact hq_ne_Ru (eq_of_two_edges_in_tri hqG.card_eq
      (lt.valid.O_pack.1 Ru_q (unpairedRoots_subset _ _ (hRu1_eq ▸ hRu₁))).card_eq
      hene he₁_in_q he₂_in_q (hRu1_eq ▸ he₁Ru₁) (hRu2_eq ▸ he₂Ru₂))
  subst he_eq
  -- Step 3: Destructure R = {u, v, z} and A_R = {u, v, x}.
  obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, hinter⟩ :=
    two_tris_sharing_edge_destruct
      (lt.valid.O_pack.1 R (pairedRoots_subset lt.O lt.A hRp)).card_eq
      (lt.valid.A_pack.1 A_R hAR).card_eq
      (outerPageOf_ne_root lt.valid.O_pack lt.valid.A_one_blue hRp).symm
      (fun hd => outerPageOf_meets hRp hd.symm)
  have hT₁g : T₁ ∈ boundaryGroup G lt.O lt.A lt.P R := mem_boundaryGroup_iff.mpr ⟨hT₁, rfl⟩
  have hT₂g : T₂ ∈ boundaryGroup G lt.O lt.A lt.P R := mem_boundaryGroup_iff.mpr ⟨hT₂, hReq_pos.symm⟩
  -- Each of T₁, T₂ uses one of the outer gates s(u, x), s(v, x), and they cannot use the same one!
  have hgate_of : ∀ S ∈ boundaryGroup G lt.O lt.A lt.P R,
      s(u, x) ∈ triEdges S ∨ s(v, x) ∈ triEdges S := by
    intro S hS
    have ⟨hSb, hSp⟩ := mem_boundaryGroup_iff.mp hS
    have hm := (posOfBoundary_spec lt hSb).2.1
    rw [hSp, Finset.not_disjoint_iff] at hm
    obtain ⟨g, hgS, hgAR⟩ := hm
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspS⟩ := hSb.edges_props
    have hg_not_sp : g ≠ s(u, v) := by
      intro hEq; subst hEq
      apply Finset.disjoint_left.mp hspS hgS
      refine Finset.mem_biUnion.mpr ⟨R, hRp, ?_⟩
      rw [spineEdgeSet, hinter]; exact Finset.mem_singleton_self _
    change g ∈ triEdges A_R at hgAR
    rw [hAReq, triEdges_triple huv hux hvx, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hgAR
    rcases hgAR with rfl | rfl | rfl
    · exact (hg_not_sp rfl).elim
    · exact Or.inl hgS
    · exact Or.inr hgS
  have he₁_not_ux : e₁ ≠ s(u, x) := fun h => by
    have hux_notO : s(u, x) ∉ packEdges lt.O := by
      intro huO
      obtain ⟨R', hR'O, huR'⟩ := mem_packEdges_iff.mp huO
      have hR'eq : R' = R := rootOfOuter_eq_of_mem lt.valid.O_pack lt.valid.A_one_blue hAR hR'O
        (fun hd => Finset.disjoint_left.mp hd
          (by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩) huR')
        |>.symm.trans (rootOfOuter_outerPageOf lt.valid.O_pack lt.valid.A_one_blue hRp)
      subst hR'eq
      have hmem : s(u, x) ∈ triEdges R ∩ triEdges A_R :=
        Finset.mem_inter.mpr ⟨huR', by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩⟩
      rw [hinter, Finset.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvx h2.symm
      · exact huv h1
    exact hux_notO (h ▸ he₁O)
  have he₁_not_vx : e₁ ≠ s(v, x) := fun h => by
    have hvx_notO : s(v, x) ∉ packEdges lt.O := by
      intro hvO
      obtain ⟨R', hR'O, hvR'⟩ := mem_packEdges_iff.mp hvO
      have hR'eq : R' = R := rootOfOuter_eq_of_mem lt.valid.O_pack lt.valid.A_one_blue hAR hR'O
        (fun hd => Finset.disjoint_left.mp hd
          (by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩) hvR')
        |>.symm.trans (rootOfOuter_outerPageOf lt.valid.O_pack lt.valid.A_one_blue hRp)
      subst hR'eq
      have hmem : s(v, x) ∈ triEdges R ∩ triEdges A_R :=
        Finset.mem_inter.mpr ⟨hvR', by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩⟩
      rw [hinter, Finset.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv h1.symm
      · exact hux h2.symm
    exact hvx_notO (h ▸ he₁O)
  -- Since T₁ ≠ T₂ both contain e₁, they must use distinct outer gates!
  have htwo : ∃ y : V, y ≠ u ∧ y ≠ v ∧ y ≠ x ∧
      ((T₁ = {u, x, y} ∧ T₂ = {v, x, y}) ∨ (T₁ = {v, x, y} ∧ T₂ = {u, x, y})) := by
    rcases hgate_of T₁ hT₁g with h1u | h1v <;> rcases hgate_of T₂ hT₂g with h2u | h2v
    · exact (hTne (eq_of_two_edges_in_tri hT₁.1.card_eq hT₂.1.card_eq he₁_not_ux.symm
        h1u (by rw [hET₁]; simp) h2u (by rw [hET₂]; simp))).elim
    · obtain ⟨y, hyu, hyv, hyx, h1, h2⟩ :=
        boundary_group_two_gates_same_third lt hRp huv hinter hT₁g hT₂g h1u h2v
      exact ⟨y, hyu, hyv, hyx, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨y, hyu, hyv, hyx, h2, h1⟩ :=
        boundary_group_two_gates_same_third lt hRp huv hinter hT₂g hT₁g h2u h1v
      exact ⟨y, hyu, hyv, hyx, Or.inr ⟨h1, h2⟩⟩
    · exact (hTne (eq_of_two_edges_in_tri hT₁.1.card_eq hT₂.1.card_eq he₁_not_vx.symm
        h1v (by rw [hET₁]; simp) h2v (by rw [hET₂]; simp))).elim
  obtain ⟨y, hyu, hyv, hyx, hpair⟩ := htwo
  -- Hence e₁ = s(x, y) (the unique shared edge of {u, x, y} and {v, x, y})!
  have hxy_eq : e₁ = s(x, y) := by
    have h1m : e₁ ∈ triEdges ({u, x, y} : Finset V) := by
      rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1, hET₁]; simp
      · rw [← h2, hET₂]; simp
    have h2m : e₁ ∈ triEdges ({v, x, y} : Finset V) := by
      rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2, hET₂]; simp
      · rw [← h1, hET₁]; simp
    rw [triEdges_triple hux hyu.symm hyx.symm, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at h1m
    rw [triEdges_triple hvx hyv.symm hyx.symm, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at h2m
    rcases h1m with rfl | rfl | rfl
    · exact (he₁_not_ux rfl).elim
    · rcases h2m with h | h | h
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (huv h1).elim
        · exact (hux h1).elim
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (huv h1).elim
        · exact (hyu h1.symm).elim
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hux h1).elim
        · exact (hyu h1.symm).elim
    · rfl
  -- All four edges s(u, x), s(v, x), s(u, y), s(v, y) are red (∉ packEdges lt.O)!
  have h4red : s(u, x) ∉ packEdges lt.O ∧ s(v, x) ∉ packEdges lt.O ∧
      s(u, y) ∉ packEdges lt.O ∧ s(v, y) ∉ packEdges lt.O := by
    have hux_red : s(u, x) ∉ packEdges lt.O := fun h => by
      have hm : s(u, x) ∈ triEdges R ∩ triEdges A_R := Finset.mem_inter.mpr ⟨(by
        obtain ⟨R', hR'O, huR'⟩ := mem_packEdges_iff.mp h
        have hEq := (rootOfOuter_eq_of_mem lt.valid.O_pack lt.valid.A_one_blue hAR hR'O
          (fun hd => Finset.disjoint_left.mp hd
            (by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩) huR')).symm.trans
          (rootOfOuter_outerPageOf lt.valid.O_pack lt.valid.A_one_blue hRp)
        exact hEq ▸ huR'), by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩⟩
      rw [hinter, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvx h2.symm
      · exact huv h1
    have hvx_red : s(v, x) ∉ packEdges lt.O := fun h => by
      have hm : s(v, x) ∈ triEdges R ∩ triEdges A_R := Finset.mem_inter.mpr ⟨(by
        obtain ⟨R', hR'O, hvR'⟩ := mem_packEdges_iff.mp h
        have hEq := (rootOfOuter_eq_of_mem lt.valid.O_pack lt.valid.A_one_blue hAR hR'O
          (fun hd => Finset.disjoint_left.mp hd
            (by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩) hvR')).symm.trans
          (rootOfOuter_outerPageOf lt.valid.O_pack lt.valid.A_one_blue hRp)
        exact hEq ▸ hvR'), by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩⟩
      rw [hinter, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv h1.symm
      · exact hux h2.symm
    have hred_third : ∀ S, IsBoundaryTri G lt.O lt.A lt.P S →
        ∀ a : V, a ≠ x → a ≠ y → S = {a, x, y} → s(a, y) ∉ packEdges lt.O := by
      intro S hSb a hax hay hSeq hmem
      have h1blue : blueCount lt.O S = 1 :=
        hSb.edges_props.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hne_ay_xy : s(a, y) ≠ s(x, y) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hax h1
        · exact hay h1
      have hsub2 : ({s(a, y), s(x, y)} : Finset (Sym2 V)) ⊆ triEdges S ∩ packEdges lt.O := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by rw [hSeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hay⟩, hmem⟩
        · exact Finset.mem_inter.mpr ⟨by rw [hSeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hyx.symm⟩,
            hxy_eq ▸ he₁O⟩
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne_ay_xy] at hc
      unfold blueCount at h1blue
      omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hux_red, hvx_red, hred_third T₁ hT₁ u hux hyu.symm h1, hred_third T₂ hT₂ v hvx hyv.symm h2⟩
    · exact ⟨hux_red, hvx_red, hred_third T₂ hT₂ u hux hyu.symm h2, hred_third T₁ hT₁ v hvx hyv.symm h1⟩
  -- Step 4: Examine q = {x, y, w} and its red base eb = s(p, w) with p ∈ {x, y}, w ∉ {u, v}.
  have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (lt.valid.P_pack.1 q (Q_subset _ _ hqQ))).1
  have hqA : Disjoint (triEdges q) (packEdges lt.A) :=
    (isNClique_deleteEdges_iff.mp (lt.valid.P_pack.1 q (Q_subset _ _ hqQ))).2
  obtain ⟨w, _, hxw, hyw, hqeq, hEq_edges⟩ := tri_destruct_of_mem_triEdges hqG.card_eq (hxy_eq ▸ he₁_in_q)
  have hwu : w ≠ u := by
    intro h; subst h
    exact Finset.disjoint_left.mp hqA
      (by rw [hqeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux.symm⟩)
      (mem_packEdges_iff.mpr ⟨A_R, hAR, by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux.symm⟩⟩)
  have hwv : w ≠ v := by
    intro h; subst h
    exact Finset.disjoint_left.mp hqA
      (by rw [hqeq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx.symm⟩)
      (mem_packEdges_iff.mpr ⟨A_R, hAR, by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx.symm⟩⟩)
  -- Extract free page F of q meeting R = {u, v, z}.
  obtain ⟨eb, heb_q, heb_red, heb_F, hF_other⟩ := hF.2
  have heb_cases : eb = s(x, w) ∨ eb = s(y, w) := by
    rw [hEq_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heb_q
    rcases heb_q with rfl | rfl | rfl
    · exact (heb_red (hxy_eq ▸ he₁O)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Obtain the edge eR ∈ triEdges F ∩ triEdges R.
  have hmFR := hFR F hF
  rw [Finset.not_disjoint_iff] at hmFR
  obtain ⟨eR, heRF, heRR⟩ := hmFR
  have heR_not_uv : eR ≠ s(u, v) := by
    intro hEq; subst hEq
    exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp hF.1).2 heRF
      (mem_packEdges_iff.mpr ⟨A_R, hAR, by rw [hAReq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩⟩)
  -- So eR = s(u, z) or eR = s(v, z), hence some a ∈ {u, v} lies in F!
  have ha_in_F : u ∈ F ∨ v ∈ F := by
    change eR ∈ triEdges R at heRR
    rw [hReq, triEdges_triple huv huz hvz, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at heRR
    rcases heRR with rfl | rfl | rfl
    · exact (heR_not_uv rfl).elim
    · exact Or.inl (mem_of_mem_edge_of_mem_triEdges heRF (by simp))
    · exact Or.inr (mem_of_mem_edge_of_mem_triEdges heRF (by simp))
  -- For eb = s(p, w) with p ∈ {x, y}, the side s(p, a) lies in F, differs from eb, so must be blue, contradicting h4red!
  rcases heb_cases with rfl | rfl <;> rcases ha_in_F with haF | haF
  · have hpx : s(u, x) ∈ triEdges F :=
      mem_triEdges_mk_iff.mpr ⟨haF, mem_of_mem_edge_of_mem_triEdges heb_F (by simp), hux⟩
    have hne : s(u, x) ≠ s(x, w) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hux h1
      · exact hwu h1.symm
    exact h4red.1 (hF_other _ hpx hne).1
  · have hpx : s(v, x) ∈ triEdges F :=
      mem_triEdges_mk_iff.mpr ⟨haF, mem_of_mem_edge_of_mem_triEdges heb_F (by simp), hvx⟩
    have hne : s(v, x) ≠ s(x, w) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvx h1
      · exact hwv h1.symm
    exact h4red.2.1 (hF_other _ hpx hne).1
  · have hpy : s(u, y) ∈ triEdges F :=
      mem_triEdges_mk_iff.mpr ⟨haF, mem_of_mem_edge_of_mem_triEdges heb_F (by simp), hyu.symm⟩
    have hne : s(u, y) ≠ s(y, w) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hyu h1.symm
      · exact hwu h1.symm
    exact h4red.2.2.1 (hF_other _ hpy hne).1
  · have hpy : s(v, y) ∈ triEdges F :=
      mem_triEdges_mk_iff.mpr ⟨haF, mem_of_mem_edge_of_mem_triEdges heb_F (by simp), hyv.symm⟩
    have hne : s(v, y) ≠ s(y, w) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hyv h1.symm
      · exact hwv h1.symm
    exact h4red.2.2.2 (hF_other _ hpy hne).1
