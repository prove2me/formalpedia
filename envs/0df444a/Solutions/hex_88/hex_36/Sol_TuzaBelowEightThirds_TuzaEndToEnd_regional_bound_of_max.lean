-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_of_max
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:38.495088+00:00
-- url     : https://prove2.me/submissions/d1d3ab84-e683-4319-9596-7efc171e7054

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
import Theorems.hex_a3.hex_cf.Thm_TuzaBelowEightThirds_TuzaEndToEnd_anchored_of_domains_of_max
import Theorems.hex_56.hex_27.Thm_TuzaBelowEightThirds_TuzaEndToEnd_extra_set_hits_domain_of_max
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
import Theorems.hex_1a.hex_e6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_classify_four_face
import Theorems.hex_dc.hex_b2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_common_subset_base
import Theorems.hex_5b.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_sdiff_base_two_colorable
import Theorems.hex_31.hex_2b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_case3_two_packings
import Theorems.hex_9b.hex_a3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_covers_anchored
import Theorems.hex_97.hex_6b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_distinct_chosen_sources_distinct_unpaired_roots

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


/-- Two-face test: if two distinct triangles share an edge `s(u, v)`, then any
triangle meeting both contains either the shared edge `s(u, v)` or the opposite
edge `s(z, x)` joining their off-spine vertices. -/
theorem two_face_test {T₁ T₂ T : Finset V} {u v z x : V}
    (hT₁ : T₁ = {u, v, z}) (hT₂ : T₂ = {u, v, x})
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hux : u ≠ x) (hvx : v ≠ x) (hzx : z ≠ x)
    (h1 : ¬ Disjoint (triEdges T) (triEdges T₁))
    (h2 : ¬ Disjoint (triEdges T) (triEdges T₂)) :
    s(u, v) ∈ triEdges T ∨ s(z, x) ∈ triEdges T := by
  by_cases huvT : s(u, v) ∈ triEdges T
  · exact Or.inl huvT
  · right
    rw [Finset.not_disjoint_iff] at h1 h2
    obtain ⟨e₁, he₁T, he₁1⟩ := h1
    obtain ⟨e₂, he₂T, he₂2⟩ := h2
    rw [hT₁, triEdges_triple huv huz hvz] at he₁1
    rw [hT₂, triEdges_triple huv hux hvx] at he₂2
    have hzT : z ∈ T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁1
      rcases he₁1 with rfl | rfl | rfl
      · exact (huvT he₁T).elim
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
    have hxT : x ∈ T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₂2
      rcases he₂2 with rfl | rfl | rfl
      · exact (huvT he₂T).elim
      · exact mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
    exact mem_triEdges_mk_iff.mpr ⟨hzT, hxT, hzx⟩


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


 theorem fourFaceBase_subset_edges {T₁ T₂ T₃ T₄ : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) :
    fourFaceBase fc ⊆ triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄ := by
  cases fc with
  | case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    intro e he
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton] at he
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvc hwc,
      triEdges_triple hvw hvd hwd, triEdges_triple hwd hwz hdz]
    rcases he with rfl | rfl <;> simp
  | case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄ =>
    intro e he
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton] at he
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvc hwc,
      triEdges_triple hvw hvd hwd, triEdges_triple hwd hwx hdx]
    rcases he with rfl | rfl | rfl | rfl <;> simp
  | case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    intro e he
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton] at he
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvc hwc,
      triEdges_triple hvw hvd hwd, triEdges_triple hvd hvz hdz]
    rcases he with rfl | rfl <;> simp


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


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
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    tau G + A.card + (touchedPairedRoots O A Qs).card ≤ 3 * O.card := by
  classical
  let P_rt := pairedRoots O A
  let U_rt := unpairedRoots O A
  let T_rt := touchedPairedRoots O A Qs
  let UT_rt := untouchedPairedRoots O A Qs
  -- Choose one incident source in Qs for each touched paired root.
  let chosenSrc : Finset V → Finset V := fun R =>
    if h : ∃ q ∈ Qs, ¬ Disjoint (triEdges q) (triEdges R) then Classical.choose h else ∅
  have hSrc : ∀ R ∈ T_rt, chosenSrc R ∈ Qs ∧ ¬ Disjoint (triEdges (chosenSrc R)) (triEdges R) := by
    intro R hR
    have hex : ∃ q ∈ Qs, ¬ Disjoint (triEdges q) (triEdges R) :=
      (mem_touchedPairedRoots_iff.mp hR).2
    simpa only [chosenSrc, hex, ↓reduceDIte] using Classical.choose_spec hex
  -- Unique unpaired root of chosenSrc R for each R ∈ T_rt.
  let chosenUnp : Finset V → Finset V := fun R =>
    if h : ∃ R_u ∈ U_rt, ¬ Disjoint (triEdges (chosenSrc R)) (triEdges R_u)
    then Classical.choose h else ∅
  have hUnp : ∀ R ∈ T_rt,
      chosenUnp R ∈ U_rt ∧ ¬ Disjoint (triEdges (chosenSrc R)) (triEdges (chosenUnp R)) := by
    intro R hR
    have hRp : R ∈ P_rt := touchedPairedRoots_subset O A Qs hR
    obtain ⟨R_u, hRu, _⟩ := source_exists_unique_unpaired_root hO hO_max hA hAb hQ hQr
      (hSrc R hR).1 hRp (hSrc R hR).2
    have hex : ∃ R_u ∈ U_rt, ¬ Disjoint (triEdges (chosenSrc R)) (triEdges R_u) := ⟨R_u, hRu⟩
    simpa only [chosenUnp, hex, ↓reduceDIte] using Classical.choose_spec hex
  have hUnp_inj : ∀ R₁ ∈ T_rt, ∀ R₂ ∈ T_rt, chosenUnp R₁ = chosenUnp R₂ → R₁ = R₂ := by
    intro R₁ h1 R₂ h2 hEq
    by_contra hne
    have h1p := touchedPairedRoots_subset O A Qs h1
    have h2p := touchedPairedRoots_subset O A Qs h2
    exact distinct_chosen_sources_distinct_unpaired_roots hO hO_max hA hAb hQ hQr
      h1p h2p hne (hSrc R₁ h1).1 (hSrc R₂ h2).1 (hSrc R₁ h1).2 (hSrc R₂ h2).2
      (unpairedRoots_subset O A (hUnp R₁ h1).1) (hUnp R₁ h1).2 (hEq ▸ (hUnp R₂ h2).2)
  have hSrc_inj : ∀ R₁ ∈ T_rt, ∀ R₂ ∈ T_rt, chosenSrc R₁ = chosenSrc R₂ → R₁ = R₂ := by
    intro R₁ h1 R₂ h2 hEq
    exact source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr
      (hSrc R₁ h1).1 (touchedPairedRoots_subset O A Qs h1) (touchedPairedRoots_subset O A Qs h2)
      (hSrc R₁ h1).2 (hEq ▸ (hSrc R₂ h2).2)
  let usedUnp : Finset (Finset V) := T_rt.image chosenUnp
  have husedUnp_sub : usedUnp ⊆ U_rt := by
    intro R hR
    obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hR
    exact (hUnp R₀ hR₀).1
  have husedUnp_card : usedUnp.card = T_rt.card :=
    Finset.card_image_of_injOn (fun R₁ h1 R₂ h2 hEq => hUnp_inj R₁ h1 R₂ h2 hEq)
  let remUnp : Finset (Finset V) := U_rt \ usedUnp
  -- Index set I = O \ usedUnp, partitioned into remUnp, UT_rt, T_rt.
  let I : Finset (Finset V) := O \ usedUnp
  have hI_part : ∀ R ∈ I, (R ∈ remUnp) ∨ (R ∈ UT_rt) ∨ (R ∈ T_rt) := by
    intro R hR
    rw [Finset.mem_sdiff] at hR
    by_cases hp : R ∈ P_rt
    · by_cases ht : R ∈ T_rt
      · exact Or.inr (Or.inr ht)
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hp, ht⟩))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hR.1, hp⟩, hR.2⟩)
  -- Helper: four-face case witness for R ∈ T_rt.
  have hff_ex : ∀ R ∈ T_rt,
      Nonempty (FourFaceCase V (outerPageOf O A R) R (chosenSrc R) (chosenUnp R)) := by
    intro R hR
    have hRp : R ∈ P_rt := touchedPairedRoots_subset O A Qs hR
    have hRO : R ∈ O := pairedRoots_subset O A hRp
    have hAR : outerPageOf O A R ∈ A := outerPageOf_mem hRp
    have hq : chosenSrc R ∈ Qs := (hSrc R hR).1
    have hRu : chosenUnp R ∈ U_rt := (hUnp R hR).1
    have hRuO : chosenUnp R ∈ O := unpairedRoots_subset O A hRu
    have hqG : G.IsNClique 3 (chosenSrc R) := (isNClique_deleteEdges_iff.mp (hQ.1 _ hq)).1
    have hqA : Disjoint (triEdges (chosenSrc R)) (packEdges A) :=
      (isNClique_deleteEdges_iff.mp (hQ.1 _ hq)).2
    have hRneRu : R ≠ chosenUnp R := fun h => (Finset.mem_sdiff.mp hRu).2 (h ▸ hRp)
    have hq_ne_R : chosenSrc R ≠ R := by
      intro hEq
      have h1 := hQr _ hq; rw [hEq] at h1; have h0 := redCount_of_mem hRO; omega
    have hq_ne_Ru : chosenSrc R ≠ chosenUnp R := by
      intro hEq
      have h1 := hQr _ hq; rw [hEq] at h1; have h0 := redCount_of_mem hRuO; omega
    exact classify_four_face
      (hA.1 _ hAR).card_eq (hO.1 R hRO).card_eq hqG.card_eq (hO.1 _ hRuO).card_eq
      (outerPageOf_meets hRp)
      (fun hd => (hSrc R hR).2 hd.symm)
      (hUnp R hR).2
      ((hqA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨_, hAR, he⟩)).symm)
      (outerPageOf_disjoint_other_root hO hAb hRp hRuO hRneRu.symm)
      (hO.2 hRO hRuO hRneRu)
      (outerPageOf_ne_root hO hAb hRp)
      hq_ne_R.symm hq_ne_Ru
  -- Two-face destruct helper for R ∈ UT_rt.
  have h2f_ex : ∀ R ∈ UT_rt,
      ∃ u v z x : V, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ u ≠ x ∧ v ≠ x ∧ z ≠ x ∧
        R = {u, v, z} ∧ outerPageOf O A R = {u, v, x} ∧
        triEdges R ∩ triEdges (outerPageOf O A R) = {s(u, v)} := by
    intro R hR
    have hRp : R ∈ P_rt := untouchedPairedRoots_subset O A Qs hR
    exact two_tris_sharing_edge_destruct
      (hO.1 R (pairedRoots_subset O A hRp)).card_eq
      (hA.1 _ (outerPageOf_mem hRp)).card_eq
      (outerPageOf_ne_root hO hAb hRp).symm
      (fun hd => outerPageOf_meets hRp hd.symm)
  -- Define domains D : Finset V → Domain G on I.
  let domEdges : Finset V → Finset (Sym2 V) := fun R =>
    if R ∈ T_rt then
      triEdges (outerPageOf O A R) ∪ triEdges R ∪ triEdges (chosenSrc R) ∪ triEdges (chosenUnp R)
    else if R ∈ UT_rt then
      triEdges R ∪ triEdges (outerPageOf O A R)
    else
      triEdges R
  let domQuota : Finset V → ℕ := fun R => if R ∈ T_rt then 2 else 1
  let domOpts : Finset V → Finset (Finset (Finset V)) := fun R =>
    if R ∈ T_rt then
      {{outerPageOf O A R, chosenSrc R}, {outerPageOf O A R, chosenUnp R}, {R, chosenUnp R}}
    else if R ∈ UT_rt then
      {{R}, {outerPageOf O A R}}
    else
      {{R}}
  -- Verify options validity for each R ∈ I.
  have hdom_valid : ∀ R ∈ I, (domOpts R).Nonempty ∧
      ∀ P ∈ domOpts R, IsTrianglePacking G P ∧ P.card = domQuota R ∧ packEdges P ⊆ domEdges R := by
    intro R hR
    have hRO : R ∈ O := (Finset.mem_sdiff.mp hR).1
    by_cases ht : R ∈ T_rt
    · have hRp : R ∈ P_rt := touchedPairedRoots_subset O A Qs ht
      have hAR : outerPageOf O A R ∈ A := outerPageOf_mem hRp
      have hq : chosenSrc R ∈ Qs := (hSrc R ht).1
      have hRu : chosenUnp R ∈ U_rt := (hUnp R ht).1
      have hRuO : chosenUnp R ∈ O := unpairedRoots_subset O A hRu
      have hqG : G.IsNClique 3 (chosenSrc R) := (isNClique_deleteEdges_iff.mp (hQ.1 _ hq)).1
      have hqA : Disjoint (triEdges (chosenSrc R)) (packEdges A) :=
        (isNClique_deleteEdges_iff.mp (hQ.1 _ hq)).2
      have hRneRu : R ≠ chosenUnp R := fun h => (Finset.mem_sdiff.mp hRu).2 (h ▸ hRp)
      have hd_AR_q : Disjoint (triEdges (outerPageOf O A R)) (triEdges (chosenSrc R)) :=
        (hqA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨_, hAR, he⟩)).symm
      have hd_AR_Ru : Disjoint (triEdges (outerPageOf O A R)) (triEdges (chosenUnp R)) :=
        outerPageOf_disjoint_other_root hO hAb hRp hRuO hRneRu.symm
      have hd_R_Ru : Disjoint (triEdges R) (triEdges (chosenUnp R)) := hO.2 hRO hRuO hRneRu
      have hne_AR_q : outerPageOf O A R ≠ chosenSrc R := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hqG.card_eq
        exact Finset.disjoint_left.mp hd_AR_q (h ▸ he) he
      have hne_AR_Ru : outerPageOf O A R ≠ chosenUnp R := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (hO.1 _ hRuO).card_eq
        exact Finset.disjoint_left.mp hd_AR_Ru (h ▸ he) he
      refine ⟨⟨{outerPageOf O A R, chosenSrc R}, by simp [domOpts, ht]⟩, ?_⟩
      intro P hP
      simp only [domOpts, domQuota, domEdges, ht, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hP ⊢
      rcases hP with rfl | rfl | rfl
      · refine ⟨(isTrianglePacking_singleton hqG).insert (hA.1 _ hAR) (by simpa using hd_AR_q),
          Finset.card_pair hne_AR_q, ?_⟩
        intro e he; simp only [packEdges_insert, packEdges_singleton, Finset.mem_union] at he ⊢
        rcases he with h | h <;> simp [h]
      · refine ⟨(isTrianglePacking_singleton (hO.1 _ hRuO)).insert (hA.1 _ hAR)
          (by simpa using hd_AR_Ru), Finset.card_pair hne_AR_Ru, ?_⟩
        intro e he; simp only [packEdges_insert, packEdges_singleton, Finset.mem_union] at he ⊢
        rcases he with h | h <;> simp [h]
      · refine ⟨(isTrianglePacking_singleton (hO.1 _ hRuO)).insert (hO.1 R hRO)
          (by simpa using hd_R_Ru), Finset.card_pair hRneRu, ?_⟩
        intro e he; simp only [packEdges_insert, packEdges_singleton, Finset.mem_union] at he ⊢
        rcases he with h | h <;> simp [h]
    · by_cases hut : R ∈ UT_rt
      · have hRp : R ∈ P_rt := untouchedPairedRoots_subset O A Qs hut
        have hAR : outerPageOf O A R ∈ A := outerPageOf_mem hRp
        refine ⟨⟨{R}, by simp [domOpts, ht, hut]⟩, ?_⟩
        intro P hP
        simp only [domOpts, domQuota, domEdges, ht, hut, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hP ⊢
        rcases hP with rfl | rfl
        · exact ⟨isTrianglePacking_singleton (hO.1 R hRO), Finset.card_singleton R,
            by rw [packEdges_singleton]; exact Finset.subset_union_left⟩
        · exact ⟨isTrianglePacking_singleton (hA.1 _ hAR), Finset.card_singleton _,
            by rw [packEdges_singleton]; exact Finset.subset_union_right⟩
      · refine ⟨⟨{R}, by simp [domOpts, ht, hut]⟩, ?_⟩
        intro P hP
        simp only [domOpts, domQuota, domEdges, ht, hut, ↓reduceIte, Finset.mem_singleton] at hP ⊢
        subst hP
        exact ⟨isTrianglePacking_singleton (hO.1 R hRO), Finset.card_singleton R,
          by rw [packEdges_singleton]⟩
  -- Build Domain G for every R (dummy empty domain outside I).
  let D : Finset V → Domain G := fun R =>
    if hR : R ∈ I then
      ⟨domEdges R, domQuota R, domOpts R, (hdom_valid R hR).1, (hdom_valid R hR).2⟩
    else
      ⟨∅, 0, {∅}, ⟨∅, Finset.mem_singleton_self ∅⟩, fun P hP => by
        rw [Finset.mem_singleton.mp hP]
        exact ⟨isTrianglePacking_empty G, Finset.card_empty, by simp⟩⟩
  -- Verify pairwise edge-disjointness of domains on I.
  have hdom_disj : (I : Set (Finset V)).Pairwise (fun R₁ R₂ => Disjoint (D R₁).edges (D R₂).edges) := by
    intro R₁ h1 R₂ h2 hne
    have h1I : R₁ ∈ I := Finset.mem_coe.mp h1
    have h2I : R₂ ∈ I := Finset.mem_coe.mp h2
    simp only [D, h1I, h2I, ↓reduceDIte]
    -- Every edge of domEdges R belongs to:
    -- (a) a root in {R} (or {R, chosenUnp R} if R ∈ T_rt),
    -- (b) an outer page outerPageOf O A R (if R ∈ P_rt), or
    -- (c) a source chosenSrc R (if R ∈ T_rt).
    -- Show every blue edge of domEdges R lies in R (or R ∪ chosenUnp R),
    -- every red edge in packEdges A lies in outerPageOf O A R,
    -- every red edge outside packEdges A lies in chosenSrc R.
    have hblue_owner : ∀ R ∈ I, ∀ e ∈ domEdges R, e ∈ packEdges O →
        e ∈ triEdges R ∨ (R ∈ T_rt ∧ e ∈ triEdges (chosenUnp R)) := by
      intro R hRI e he heO
      have hRO : R ∈ O := (Finset.mem_sdiff.mp hRI).1
      by_cases ht : R ∈ T_rt
      · have hRp : R ∈ P_rt := touchedPairedRoots_subset O A Qs ht
        simp only [domEdges, ht, ↓reduceIte, Finset.mem_union] at he
        rcases he with ((hAR | hR') | hq) | hRu
        · obtain ⟨R', hR'O, heR'⟩ := mem_packEdges_iff.mp heO
          by_cases hEq : R' = R
          · exact Or.inl (hEq ▸ heR')
          · exact (Finset.disjoint_left.mp
              (outerPageOf_disjoint_other_root hO hAb hRp hR'O hEq) hAR heR').elim
        · exact Or.inl hR'
        · obtain ⟨R', hR'O, heR'⟩ := mem_packEdges_iff.mp heO
          have hqG : G.IsNClique 3 (chosenSrc R) :=
            (isNClique_deleteEdges_iff.mp (hQ.1 _ (hSrc R ht).1)).1
          obtain ⟨S₁, _, S₂, _, _, _, _, hall⟩ :=
            source_meets_exact_two_roots hO hqG.card_eq (hQr _ (hSrc R ht).1)
          have hRuO : chosenUnp R ∈ O := unpairedRoots_subset O A (hUnp R ht).1
          have hRneRu : R ≠ chosenUnp R :=
            fun h => (Finset.mem_sdiff.mp (hUnp R ht).1).2 (h ▸ hRp)
          have h12 : (R = S₁ ∧ chosenUnp R = S₂) ∨ (R = S₂ ∧ chosenUnp R = S₁) := by
            rcases hall R hRO (hSrc R ht).2 with hR1 | hR2 <;>
              rcases hall (chosenUnp R) hRuO (hUnp R ht).2 with hU1 | hU2
            · exact (hRneRu (hR1.trans hU1.symm)).elim
            · exact Or.inl ⟨hR1, hU2⟩
            · exact Or.inr ⟨hR2, hU1⟩
            · exact (hRneRu (hR2.trans hU2.symm)).elim
          have hR'eq := hall R' hR'O (fun hd => Finset.disjoint_left.mp hd hq heR')
          rcases h12 with ⟨hR1, hU2⟩ | ⟨hR2, hU1⟩
          · rcases hR'eq with rfl | rfl
            · exact Or.inl (hR1 ▸ heR')
            · exact Or.inr ⟨ht, hU2 ▸ heR'⟩
          · rcases hR'eq with rfl | rfl
            · exact Or.inr ⟨ht, hU1 ▸ heR'⟩
            · exact Or.inl (hR2 ▸ heR')
        · exact Or.inr ⟨ht, hRu⟩
      · by_cases hut : R ∈ UT_rt
        · have hRp : R ∈ P_rt := untouchedPairedRoots_subset O A Qs hut
          simp only [domEdges, ht, hut, ↓reduceIte, Finset.mem_union] at he
          rcases he with hR' | hAR
          · exact Or.inl hR'
          · obtain ⟨R', hR'O, heR'⟩ := mem_packEdges_iff.mp heO
            by_cases hEq : R' = R
            · exact Or.inl (hEq ▸ heR')
            · exact (Finset.disjoint_left.mp
                (outerPageOf_disjoint_other_root hO hAb hRp hR'O hEq) hAR heR').elim
        · simp only [domEdges, ht, hut, ↓reduceIte] at he
          exact Or.inl he
    rw [Finset.disjoint_left]
    intro e he1 he2
    by_cases heO : e ∈ packEdges O
    · have h1b := hblue_owner R₁ h1I e he1 heO
      have h2b := hblue_owner R₂ h2I e he2 heO
      have hR₁O : R₁ ∈ O := (Finset.mem_sdiff.mp h1I).1
      have hR₂O : R₂ ∈ O := (Finset.mem_sdiff.mp h2I).1
      rcases h1b with heR1 | ⟨ht1, heU1⟩ <;> rcases h2b with heR2 | ⟨ht2, heU2⟩
      · exact hne (owner_eq_of_mem_triEdges hO hR₁O hR₂O heR1 heR2)
      · have hEq := owner_eq_of_mem_triEdges hO hR₁O
          (unpairedRoots_subset O A (hUnp R₂ ht2).1) heR1 heU2
        exact (Finset.mem_sdiff.mp h1I).2 (hEq ▸ Finset.mem_image_of_mem chosenUnp ht2)
      · have hEq := owner_eq_of_mem_triEdges hO
          (unpairedRoots_subset O A (hUnp R₁ ht1).1) hR₂O heU1 heR2
        exact (Finset.mem_sdiff.mp h2I).2 (hEq.symm ▸ Finset.mem_image_of_mem chosenUnp ht1)
      · have hEq := owner_eq_of_mem_triEdges hO
          (unpairedRoots_subset O A (hUnp R₁ ht1).1)
          (unpairedRoots_subset O A (hUnp R₂ ht2).1) heU1 heU2
        exact hne (hUnp_inj R₁ ht1 R₂ ht2 hEq)
    · -- e is red (e ∉ packEdges O).
      have hred_owner : ∀ R ∈ I, e ∈ domEdges R →
          (R ∈ P_rt ∧ e ∈ triEdges (outerPageOf O A R)) ∨
          (R ∈ T_rt ∧ e ∈ triEdges (chosenSrc R)) := by
        intro R hRI he
        have hRO : R ∈ O := (Finset.mem_sdiff.mp hRI).1
        have he_notR : e ∉ triEdges R := fun h => heO (mem_packEdges_iff.mpr ⟨R, hRO, h⟩)
        by_cases ht : R ∈ T_rt
        · have hRuO : chosenUnp R ∈ O := unpairedRoots_subset O A (hUnp R ht).1
          have he_notRu : e ∉ triEdges (chosenUnp R) :=
            fun h => heO (mem_packEdges_iff.mpr ⟨_, hRuO, h⟩)
          simp only [domEdges, ht, ↓reduceIte, Finset.mem_union] at he
          rcases he with ((hAR | hR') | hq) | hRu
          · exact Or.inl ⟨touchedPairedRoots_subset O A Qs ht, hAR⟩
          · exact (he_notR hR').elim
          · exact Or.inr ⟨ht, hq⟩
          · exact (he_notRu hRu).elim
        · by_cases hut : R ∈ UT_rt
          · simp only [domEdges, ht, hut, ↓reduceIte, Finset.mem_union] at he
            rcases he with hR' | hAR
            · exact (he_notR hR').elim
            · exact Or.inl ⟨untouchedPairedRoots_subset O A Qs hut, hAR⟩
          · simp only [domEdges, ht, hut, ↓reduceIte] at he
            exact (he_notR he).elim
      rcases hred_owner R₁ h1I he1 with ⟨hp1, heA1⟩ | ⟨ht1, heq1⟩ <;>
        rcases hred_owner R₂ h2I he2 with ⟨hp2, heA2⟩ | ⟨ht2, heq2⟩
      · have hEq := owner_eq_of_mem_triEdges hA (outerPageOf_mem hp1) (outerPageOf_mem hp2) heA1 heA2
        exact hne (outerPageOf_inj hO hAb hp1 hp2 hEq)
      · exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp (hQ.1 _ (hSrc R₂ ht2).1)).2
          heq2 (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hp1, heA1⟩)
      · exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp (hQ.1 _ (hSrc R₁ ht1).1)).2
          heq1 (mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hp2, heA2⟩)
      · have hEq := owner_eq_of_mem_triEdges (isTrianglePacking_deleteEdges_iff.mp hQ).1
          (hSrc R₁ ht1).1 (hSrc R₂ ht2).1 heq1 heq2
        exact hne (hSrc_inj R₁ ht1 R₂ ht2 hEq)
  -- Sum of quotas equals O.card.
  have hsum_quota : ∑ R ∈ I, (D R).quota = O.card := by
    have hI_eq : ∑ R ∈ I, (D R).quota = ∑ R ∈ I, (if R ∈ T_rt then 2 else 1) := by
      refine Finset.sum_congr rfl (fun R hR => ?_)
      simp only [D, hR, ↓reduceDIte, domQuota]
    rw [hI_eq]
    have hT_sub_I : T_rt ⊆ I := by
      intro R hR
      rw [Finset.mem_sdiff]
      refine ⟨pairedRoots_subset O A (touchedPairedRoots_subset O A Qs hR), fun hmem => ?_⟩
      exact (Finset.mem_sdiff.mp (husedUnp_sub hmem)).2 (touchedPairedRoots_subset O A Qs hR)
    have hsplit : ∑ R ∈ I, (if R ∈ T_rt then 2 else 1) =
        (∑ R ∈ I, 1) + ∑ R ∈ I, (if R ∈ T_rt then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun R _ => ?_)
      by_cases h : R ∈ T_rt <;> simp [h]
    rw [hsplit, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT_sub_I]
    have hused_sub_O : usedUnp ⊆ O := husedUnp_sub.trans (unpairedRoots_subset O A)
    have hcard_I : I.card = O.card - usedUnp.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hused_sub_O]
    have hle_O : usedUnp.card ≤ O.card := Finset.card_le_card hused_sub_O
    rw [hcard_I, husedUnp_card] at *
    omega
  -- Choose a FourFaceCase witness for each R ∈ T_rt.
  let baseCov : Finset V → Finset (Sym2 V) := fun R =>
    if h : R ∈ T_rt then fourFaceBase (Classical.choice (hff_ex R h))
    else if h2 : R ∈ UT_rt then spineEdgeSet O A R
    else triEdges R
  let extraCand : Finset V → Finset (Sym2 V) := fun R =>
    if h : R ∈ T_rt then fourFaceExtra (Classical.choice (hff_ex R h))
    else if h2 : R ∈ UT_rt then oppositeEdgeSet R (outerPageOf O A R)
    else ∅
  let S0 : Finset (Sym2 V) := I.biUnion baseCov
  -- Property A: baseCov R ⊆ (D R).edges for all R ∈ I.
  have hbase_sub : ∀ R ∈ I, baseCov R ⊆ (D R).edges := by
    intro R hR
    simp only [D, hR, ↓reduceDIte]
    by_cases ht : R ∈ T_rt
    · simp only [baseCov, domEdges, ht, ↓reduceDIte, ↓reduceIte]
      exact fourFaceBase_subset_edges (Classical.choice (hff_ex R ht))
    · by_cases hut : R ∈ UT_rt
      · simp only [baseCov, domEdges, ht, hut, ↓reduceDIte, ↓reduceIte, spineEdgeSet]
        exact Finset.inter_subset_left.trans Finset.subset_union_left
      · simp only [baseCov, domEdges, ht, hut, ↓reduceDIte, ↓reduceIte]
        exact Subset.rfl
  -- Property B: every edge hitting every option of D R belongs to S0.
  have hcommon_in_S0 : ∀ R ∈ I, ∀ e : Sym2 V,
      (∀ P ∈ (D R).options, e ∈ packEdges P) → e ∈ S0 := by
    intro R hR e hall
    refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
    simp only [D, hR, ↓reduceDIte] at hall
    by_cases ht : R ∈ T_rt
    · simp only [baseCov, ht, ↓reduceDIte]
      simp only [domOpts, ht, ↓reduceIte] at hall
      have h13 := hall {outerPageOf O A R, chosenSrc R} (by simp)
      have h14 := hall {outerPageOf O A R, chosenUnp R} (by simp)
      have h24 := hall {R, chosenUnp R} (by simp)
      rw [packEdges_insert, packEdges_singleton] at h13 h14 h24
      exact fourFace_common_subset_base (Classical.choice (hff_ex R ht)) h13 h14 h24
    · by_cases hut : R ∈ UT_rt
      · simp only [baseCov, ht, hut, ↓reduceDIte, spineEdgeSet]
        simp only [domOpts, ht, hut, ↓reduceIte] at hall
        have h1 := hall {R} (by simp)
        have h2 := hall {outerPageOf O A R} (by simp)
        rw [packEdges_singleton] at h1 h2
        exact Finset.mem_inter.mpr ⟨h1, h2⟩
      · simp only [baseCov, ht, hut, ↓reduceDIte]
        simp only [domOpts, ht, hut, ↓reduceIte] at hall
        have h1 := hall {R} (by simp)
        rwa [packEdges_singleton] at h1
  -- Property C: for every R ∈ I, (D R).edges \ S0 is 2-colorable (hence triangle-free).
  have hdom_two_col : ∀ R ∈ I, ∃ f : V → Bool, ∀ e ∈ (D R).edges \ S0, isCross f e = true := by
    intro R hR
    have hsub_sdiff : (D R).edges \ S0 ⊆ (D R).edges \ baseCov R := by
      intro e he
      rw [Finset.mem_sdiff] at he ⊢
      exact ⟨he.1, fun hb => he.2 (Finset.mem_biUnion.mpr ⟨R, hR, hb⟩)⟩
    suffices h : ∃ f : V → Bool, ∀ e ∈ (D R).edges \ baseCov R, isCross f e = true by
      obtain ⟨f, hf⟩ := h
      exact ⟨f, fun e he => hf e (hsub_sdiff he)⟩
    simp only [D, hR, ↓reduceDIte]
    by_cases ht : R ∈ T_rt
    · simp only [domEdges, baseCov, ht, ↓reduceIte, ↓reduceDIte]
      exact fourFace_sdiff_base_two_colorable (Classical.choice (hff_ex R ht))
    · by_cases hut : R ∈ UT_rt
      · simp only [domEdges, baseCov, ht, hut, ↓reduceIte, ↓reduceDIte, spineEdgeSet]
        obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, hinter⟩ := h2f_ex R hut
        refine ⟨fun p => decide (p = u ∨ p = v), fun e he => ?_⟩
        rcases Finset.mem_sdiff.mp he with ⟨hmem, hnot⟩
        rw [hinter] at hnot
        rw [hAReq, hReq, triEdges_triple huv huz hvz, triEdges_triple huv hux hvx] at hmem
        simp only [Finset.mem_singleton] at hnot
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact (hnot rfl).elim
        · simp [isCross_mk, huz.symm, hvz.symm]
        · simp [isCross_mk, huz.symm, hvz.symm]
        · exact (hnot rfl).elim
        · simp [isCross_mk, hux.symm, hvx.symm]
        · simp [isCross_mk, hux.symm, hvx.symm]
      · simp only [domEdges, baseCov, ht, hut, ↓reduceIte, ↓reduceDIte, Finset.sdiff_self]
        exact ⟨fun _ => false, fun _ h => (Finset.notMem_empty _ h).elim⟩
  -- Property D: For every R ∈ I, per-domain contribution (baseCov R).card + ((extraCand R ∩ G.edgeFinset) \ S0).card
  -- is at most 3 (remUnp), 2 (UT_rt), or 4 (T_rt).
  have hcontrib : ∀ R ∈ I,
      (baseCov R).card + ((extraCand R ∩ G.edgeFinset) \ S0).card ≤
        if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3 := by
    intro R hR
    have hRO : R ∈ O := (Finset.mem_sdiff.mp hR).1
    by_cases ht : R ∈ T_rt
    · simp only [baseCov, extraCand, ht, ↓reduceDIte, ↓reduceIte]
      generalize hfc : Classical.choice (hff_ex R ht) = fc
      cases fc with
      | case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
        simp only [fourFaceBase, fourFaceExtra]
        have hb : ({s(v, c), s(w, d)} : Finset (Sym2 V)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        have he : (({s(x, w), s(v, z)} ∩ G.edgeFinset) \ S0).card ≤ 2 :=
          (Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        omega
      | case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄ =>
        simp only [fourFaceBase, fourFaceExtra, Finset.empty_inter, Finset.empty_sdiff,
          Finset.card_empty, add_zero]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      | case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
        simp only [fourFaceBase, fourFaceExtra]
        have hb : ({s(v, c), s(v, d)} : Finset (Sym2 V)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        suffices hextra : (({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0).card ≤ 2 by omega
        by_contra hgt
        -- All three edges s(x, w), s(w, z), s(x, z) must be in G.edgeFinset \ S0!
        have hcard3 : ({s(x, w), s(w, z), s(x, z)} : Finset (Sym2 V)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)
        have hsub3 : ({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0 ⊆
            {s(x, w), s(w, z), s(x, z)} :=
          Finset.sdiff_subset.trans Finset.inter_subset_left
        have hEq3 : ({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0 =
            {s(x, w), s(w, z), s(x, z)} :=
          Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hxw_in : s(x, w) ∈ G.edgeFinset ∧ s(x, w) ∉ S0 := by
          have hm : s(x, w) ∈ ({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0 :=
            hEq3.symm ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_inter] at hm
          exact ⟨hm.1.2, hm.2⟩
        have hwz_in : s(w, z) ∈ G.edgeFinset ∧ s(w, z) ∉ S0 := by
          have hm : s(w, z) ∈ ({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0 :=
            hEq3.symm ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_inter] at hm
          exact ⟨hm.1.2, hm.2⟩
        have hxz_in : s(x, z) ∈ G.edgeFinset ∧ s(x, z) ∉ S0 := by
          have hm : s(x, z) ∈ ({s(x, w), s(w, z), s(x, z)} ∩ G.edgeFinset) \ S0 :=
            hEq3.symm ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_inter] at hm
          exact ⟨hm.1.2, hm.2⟩
        -- Extract edges of T₁, T₂, T₃, T₄ in G.edgeSet.
        have hRp : R ∈ P_rt := touchedPairedRoots_subset O A Qs ht
        have hT1G : G.IsNClique 3 (outerPageOf O A R) := hA.1 _ (outerPageOf_mem hRp)
        have hT2G : G.IsNClique 3 R := hO.1 R hRO
        have hT3G : G.IsNClique 3 (chosenSrc R) :=
          (isNClique_deleteEdges_iff.mp (hQ.1 _ (hSrc R ht).1)).1
        have hT4G : G.IsNClique 3 (chosenUnp R) := hO.1 _ (unpairedRoots_subset O A (hUnp R ht).1)
        have hxwG : s(x, w) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hxw_in.1
        have hwzG : s(w, z) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hwz_in.1
        have hxzG : s(x, z) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hxz_in.1
        obtain ⟨⟨P₁, hP₁_pack, hP₁_card3, hP₁_edges0⟩, ⟨P₂, hP₂_pack, hP₂_card3, hP₂_edges0⟩⟩ :=
          fourFace_case3_two_packings hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz
            hT₁ hT₂ hT₃ hT₄ hT1G hT2G hT3G hT4G hxwG hwzG hxzG
        have hD_edges : (D R).edges =
            triEdges (outerPageOf O A R) ∪ triEdges R ∪ triEdges (chosenSrc R) ∪ triEdges (chosenUnp R) := by
          simp only [D, hR, ↓reduceDIte, domEdges, ht, ↓reduceIte]
        have hD_quota : (D R).quota = 2 := by
          simp only [D, hR, ↓reduceDIte, domQuota, ht, ↓reduceIte]
        have hP₁_card : (D R).quota < P₁.card := by omega
        have hP₂_card : (D R).quota < P₂.card := by omega
        have hP₁_edges : packEdges P₁ ⊆ (D R).edges ∪ {s(x, z), s(w, z)} := hD_edges ▸ hP₁_edges0
        have hP₂_edges : packEdges P₂ ⊆ (D R).edges ∪ {s(x, z), s(x, w)} := hD_edges ▸ hP₂_edges0
        -- Apply extra_set_hits_domain_of_max to P₁ and P₂.
        have hmax_dom : ∀ O', IsTrianglePacking G O' → O'.card ≤ ∑ i ∈ I, (D i).quota :=
          fun O' hO' => hsum_quota.symm ▸ hO_max O' hO'
        obtain ⟨j₁, hj₁I, _, hj₁_hits⟩ :=
          extra_set_hits_domain_of_max I D hdom_disj hmax_dom hR hP₁_pack hP₁_card hP₁_edges
        obtain ⟨j₂, hj₂I, _, hj₂_hits⟩ :=
          extra_set_hits_domain_of_max I D hdom_disj hmax_dom hR hP₂_pack hP₂_card hP₂_edges
        -- Helper: if {e₁, e₂} hits every option of D j and neither is in S0, both lie in (D j).edges.
        have hboth_in_dom : ∀ j ∈ I, ∀ e₁ e₂ : Sym2 V,
            e₁ ∉ S0 → e₂ ∉ S0 →
            (∀ P ∈ (D j).options, ¬ Disjoint ({e₁, e₂} : Finset (Sym2 V)) (packEdges P)) →
            e₁ ∈ (D j).edges ∧ e₂ ∈ (D j).edges := by
          intro j hjI e₁ e₂ hne₁ hne₂ hhits
          constructor
          · by_contra h1not
            apply hne₂
            apply hcommon_in_S0 j hjI e₂
            intro P hP
            have hnd := hhits P hP
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨e', he'pair, he'P⟩ := hnd
            simp only [Finset.mem_insert, Finset.mem_singleton] at he'pair
            rcases he'pair with rfl | rfl
            · exact (h1not (((D j).options_valid P hP).2.2 he'P)).elim
            · exact he'P
          · by_contra h2not
            apply hne₁
            apply hcommon_in_S0 j hjI e₁
            intro P hP
            have hnd := hhits P hP
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨e', he'pair, he'P⟩ := hnd
            simp only [Finset.mem_insert, Finset.mem_singleton] at he'pair
            rcases he'pair with rfl | rfl
            · exact he'P
            · exact (h2not (((D j).options_valid P hP).2.2 he'P)).elim
        obtain ⟨hxz_j1, hwz_j1⟩ := hboth_in_dom j₁ hj₁I s(x, z) s(w, z) hxz_in.2 hwz_in.2 hj₁_hits
        obtain ⟨hxz_j2, hxw_j2⟩ := hboth_in_dom j₂ hj₂I s(x, z) s(x, w) hxz_in.2 hxw_in.2 hj₂_hits
        have hj_eq : j₁ = j₂ := by
          by_contra hjne
          exact Finset.disjoint_left.mp (hdom_disj hj₁I hj₂I hjne) hxz_j1 hxz_j2
        subst hj_eq
        -- All three edges of triangle {x, w, z} lie in (D j₁).edges \ S0!
        have htri_sub : triEdges ({x, w, z} : Finset V) ⊆ (D j₁).edges \ S0 := by
          rw [triEdges_triple hwx.symm hxz hwz]
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hxw_j2, hxw_in.2⟩
          · exact Finset.mem_sdiff.mpr ⟨hxz_j1, hxz_in.2⟩
          · exact Finset.mem_sdiff.mpr ⟨hwz_j1, hwz_in.2⟩
        have hcard_xwz : ({x, w, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hwz]
          · simp [hwx.symm, hxz]
        exact not_triEdges_subset_of_two_colorable (hdom_two_col j₁ hj₁I) hcard_xwz htri_sub
    · by_cases hut : R ∈ UT_rt
      · simp only [baseCov, extraCand, ht, hut, ↓reduceDIte, ↓reduceIte]
        have hRp : R ∈ P_rt := untouchedPairedRoots_subset O A Qs hut
        have hb : (spineEdgeSet O A R).card = 1 := by
          rw [spineEdgeSet_eq_singleton hO hA hAb hRp, Finset.card_singleton]
        obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, _⟩ := h2f_ex R hut
        have hopp : (oppositeEdgeSet R (outerPageOf O A R)).card = 1 := by
          rw [hAReq, hReq, oppositeEdgeSet_triple huv huz hvz hux hvx hzx, Finset.card_singleton]
        have he : ((oppositeEdgeSet R (outerPageOf O A R) ∩ G.edgeFinset) \ S0).card ≤ 1 :=
          (Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)).trans hopp.le
        omega
      · simp only [baseCov, extraCand, ht, hut, ↓reduceDIte, ↓reduceIte,
          Finset.empty_inter, Finset.empty_sdiff, Finset.card_empty, add_zero]
        exact (card_triEdges_of_card_three (hO.1 R hRO).card_eq).le
  -- Assemble cover Ecov = S0 ∪ I.biUnion (fun R => (extraCand R ∩ G.edgeFinset) \ S0).
  let Ecov : Finset (Sym2 V) := S0 ∪ I.biUnion (fun R => (extraCand R ∩ G.edgeFinset) \ S0)
  have hcov : IsTriangleCover G Ecov := by
    intro T hT
    have hmax_dom : ∀ O', IsTrianglePacking G O' → O'.card ≤ ∑ i ∈ I, (D i).quota :=
      fun O' hO' => hsum_quota.symm ▸ hO_max O' hO'
    obtain ⟨R, hRI, hanch⟩ := anchored_of_domains_of_max I D hdom_disj hmax_dom hT
    -- Show T meets baseCov R ∪ extraCand R, hence meets Ecov (since triEdges T ⊆ G.edgeFinset).
    have hhits_be : ¬ Disjoint (triEdges T) (baseCov R ∪ extraCand R) := by
      simp only [D, hRI, ↓reduceDIte] at hanch
      by_cases ht : R ∈ T_rt
      · simp only [baseCov, extraCand, ht, ↓reduceDIte]
        simp only [domOpts, ht, ↓reduceIte] at hanch
        have h13 := hanch {outerPageOf O A R, chosenSrc R} (by simp)
        have h14 := hanch {outerPageOf O A R, chosenUnp R} (by simp)
        have h24 := hanch {R, chosenUnp R} (by simp)
        rw [packEdges_insert, packEdges_singleton] at h13 h14 h24
        exact fourFace_covers_anchored (Classical.choice (hff_ex R ht)) hT.card_eq h13 h14 h24
      · by_cases hut : R ∈ UT_rt
        · simp only [baseCov, extraCand, ht, hut, ↓reduceDIte]
          simp only [domOpts, ht, hut, ↓reduceIte] at hanch
          have h1 := hanch {R} (by simp)
          have h2 := hanch {outerPageOf O A R} (by simp)
          rw [packEdges_singleton] at h1 h2
          obtain ⟨u, v, z, x, huv, huz, hvz, hux, hvx, hzx, hReq, hAReq, hinter⟩ := h2f_ex R hut
          rcases two_face_test hReq hAReq huv huz hvz hux hvx hzx h1 h2 with hsp | hop
          · exact fun hd => Finset.disjoint_left.mp hd hsp
              (Finset.mem_union_left _ (by rw [spineEdgeSet, hinter]; simp))
          · exact fun hd => Finset.disjoint_left.mp hd hop
              (Finset.mem_union_right _
                (by rw [hAReq, hReq, oppositeEdgeSet_triple huv huz hvz hux hvx hzx]; simp))
        · simp only [baseCov, extraCand, ht, hut, ↓reduceDIte, Finset.union_empty]
          simp only [domOpts, ht, hut, ↓reduceIte] at hanch
          have h1 := hanch {R} (by simp)
          rwa [packEdges_singleton] at h1
    rw [Finset.not_disjoint_iff] at hhits_be ⊢
    obtain ⟨e, heT, he_be⟩ := hhits_be
    refine ⟨e, heT, ?_⟩
    rw [Finset.mem_union] at he_be
    rcases he_be with hb | hex
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨R, hRI, hb⟩)
    · by_cases heS0 : e ∈ S0
      · exact Finset.mem_union_left _ heS0
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨R, hRI, ?_⟩)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨hex, triEdges_subset_edgeFinset_of_isNClique hT heT⟩, heS0⟩
  -- Bound Ecov.card.
  have hEcov_le : Ecov.card ≤ ∑ R ∈ I, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) := by
    calc
      Ecov.card ≤ S0.card + (I.biUnion (fun R => (extraCand R ∩ G.edgeFinset) \ S0)).card :=
        Finset.card_union_le _ _
      _ ≤ (∑ R ∈ I, (baseCov R).card) + ∑ R ∈ I, ((extraCand R ∩ G.edgeFinset) \ S0).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = ∑ R ∈ I, ((baseCov R).card + ((extraCand R ∩ G.edgeFinset) \ S0).card) :=
        (Finset.sum_add_distrib).symm
      _ ≤ ∑ R ∈ I, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) :=
        Finset.sum_le_sum hcontrib
  -- Compute exact value of RHS: 3 * remUnp.card + 2 * UT_rt.card + 4 * T_rt.card.
  have hdisj_UT_T : Disjoint UT_rt T_rt := Finset.sdiff_disjoint
  have hdisj_rem_P : Disjoint remUnp P_rt :=
    Finset.sdiff_disjoint.mono_left Finset.sdiff_subset
  have hdisj_rem_UT : Disjoint remUnp UT_rt :=
    hdisj_rem_P.mono_right (untouchedPairedRoots_subset O A Qs)
  have hdisj_rem_T : Disjoint remUnp T_rt :=
    hdisj_rem_P.mono_right (touchedPairedRoots_subset O A Qs)
  have hI_union : I = remUnp ∪ (UT_rt ∪ T_rt) := by
    ext R
    simp only [Finset.mem_union]
    constructor
    · intro hR
      rcases hI_part R hR with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Finset.mem_sdiff.mpr ⟨unpairedRoots_subset O A (Finset.mem_sdiff.mp h).1,
          (Finset.mem_sdiff.mp h).2⟩
      · refine Finset.mem_sdiff.mpr
          ⟨pairedRoots_subset O A (untouchedPairedRoots_subset O A Qs h), fun hu => ?_⟩
        exact (Finset.mem_sdiff.mp (husedUnp_sub hu)).2 (untouchedPairedRoots_subset O A Qs h)
      · refine Finset.mem_sdiff.mpr
          ⟨pairedRoots_subset O A (touchedPairedRoots_subset O A Qs h), fun hu => ?_⟩
        exact (Finset.mem_sdiff.mp (husedUnp_sub hu)).2 (touchedPairedRoots_subset O A Qs h)
  have hdisj_rem_UTT : Disjoint remUnp (UT_rt ∪ T_rt) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_rem_UT, hdisj_rem_T⟩
  have hrhs_eq :
      (∑ R ∈ I, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3)) =
        3 * remUnp.card + 2 * UT_rt.card + 4 * T_rt.card := by
    rw [hI_union, Finset.sum_union hdisj_rem_UTT, Finset.sum_union hdisj_UT_T]
    have s1 : ∑ R ∈ remUnp, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) =
        3 * remUnp.card := by
      have hc : ∀ R ∈ remUnp, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) = 3 := by
        intro R hR
        have hnt : R ∉ T_rt := Finset.disjoint_left.mp hdisj_rem_T hR
        have hnu : R ∉ UT_rt := Finset.disjoint_left.mp hdisj_rem_UT hR
        simp [hnt, hnu]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ R ∈ UT_rt, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) =
        2 * UT_rt.card := by
      have hc : ∀ R ∈ UT_rt, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) = 2 := by
        intro R hR
        have hnt : R ∉ T_rt := Finset.disjoint_left.mp hdisj_UT_T hR
        simp [hnt, hR]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have s3 : ∑ R ∈ T_rt, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) =
        4 * T_rt.card := by
      have hc : ∀ R ∈ T_rt, (if R ∈ T_rt then 4 else if R ∈ UT_rt then 2 else 3) = 4 := by
        intro R hR; simp [hR]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [s1, s2, s3]
    omega
  -- Cardinality identities for remUnp, UT_rt, T_rt, P_rt, O.
  have hP_card : P_rt.card = A.card := card_pairedRoots_eq hO hO_max hA hAb
  have hP_split : UT_rt.card + T_rt.card = P_rt.card := by
    have hU : UT_rt ∪ T_rt = P_rt := Finset.sdiff_union_of_subset (touchedPairedRoots_subset O A Qs)
    rw [← Finset.card_union_of_disjoint hdisj_UT_T, hU]
  have hU_split : remUnp.card + T_rt.card = U_rt.card := by
    have hU : remUnp ∪ usedUnp = U_rt := Finset.sdiff_union_of_subset husedUnp_sub
    rw [← husedUnp_card, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hU]
  have hO_split : U_rt.card + P_rt.card = O.card := by
    have hU : U_rt ∪ P_rt = O := Finset.sdiff_union_of_subset (pairedRoots_subset O A)
    have hdisj_UP : Disjoint U_rt P_rt := Finset.sdiff_disjoint
    rw [← Finset.card_union_of_disjoint hdisj_UP, hU]
  have htau : tau G ≤ Ecov.card := tau_le_card hcov
  rw [hrhs_eq] at hEcov_le
  change tau G + A.card + T_rt.card ≤ 3 * O.card
  omega
