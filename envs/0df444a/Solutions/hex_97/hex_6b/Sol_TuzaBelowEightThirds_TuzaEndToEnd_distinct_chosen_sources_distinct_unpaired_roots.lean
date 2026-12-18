-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.distinct_chosen_sources_distinct_unpaired_roots
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:20.871323+00:00
-- url     : https://prove2.me/submissions/f33adf12-65bd-47c1-9170-fc5e39aceae1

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
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root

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

theorem solution {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {R₁ R₂ q₁ q₂ R_u : Finset V}
    (hR₁ : R₁ ∈ pairedRoots O A) (hR₂ : R₂ ∈ pairedRoots O A) (hRne : R₁ ≠ R₂)
    (hq₁ : q₁ ∈ Qs) (hq₂ : q₂ ∈ Qs)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R₁))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R₂))
    (hRu : R_u ∈ O)
    (hmu1 : ¬ Disjoint (triEdges q₁) (triEdges R_u))
    (hmu2 : ¬ Disjoint (triEdges q₂) (triEdges R_u)) :
    False := by
  have hqne : q₁ ≠ q₂ := by
    intro hEq
    subst hEq
    exact hRne (source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr hq₁ hR₁ hR₂ hm1 hm2)
  have hRu_unp : R_u ∈ unpairedRoots O A := by
    rw [unpairedRoots, Finset.mem_sdiff]
    refine ⟨hRu, fun hRup => ?_⟩
    have hEq1 := source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr hq₁ hR₁ hRup hm1 hmu1
    have hEq2 := source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr hq₂ hR₂ hRup hm2 hmu2
    exact hRne (hEq1.trans hEq2.symm)
  have hRu_ne1 : R_u ≠ R₁ := fun h => (Finset.mem_sdiff.mp hRu_unp).2 (h ▸ hR₁)
  have hRu_ne2 : R_u ≠ R₂ := fun h => (Finset.mem_sdiff.mp hRu_unp).2 (h ▸ hR₂)
  let A₁ := outerPageOf O A R₁
  let A₂ := outerPageOf O A R₂
  have hA₁ : A₁ ∈ A := outerPageOf_mem hR₁
  have hA₂ : A₂ ∈ A := outerPageOf_mem hR₂
  have hA₁₂_ne : A₁ ≠ A₂ := fun h => hRne (outerPageOf_inj hO hAb hR₁ hR₂ h)
  have hq₁G : G.IsNClique 3 q₁ := (isNClique_deleteEdges_iff.mp (hQ.1 q₁ hq₁)).1
  have hq₂G : G.IsNClique 3 q₂ := (isNClique_deleteEdges_iff.mp (hQ.1 q₂ hq₂)).1
  have hq₁A : Disjoint (triEdges q₁) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q₁ hq₁)).2
  have hq₂A : Disjoint (triEdges q₂) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q₂ hq₂)).2
  let O_rem := ((O.erase R₁).erase R₂).erase R_u
  have hO_rem_sub : O_rem ⊆ O :=
    ((Finset.erase_subset R_u _).trans (Finset.erase_subset R₂ _)).trans (Finset.erase_subset R₁ O)
  have hO_rem_pack : IsTrianglePacking G O_rem := hO.subset hO_rem_sub
  have hA₁_disj : Disjoint (triEdges A₁) (packEdges O_rem) := by
    have hsub : O_rem ⊆ O.erase R₁ :=
      (Finset.erase_subset R_u _).trans (Finset.erase_subset R₂ _)
    exact (outerPageOf_disjoint_O_erase hO hAb hR₁).mono_right (packEdges_mono hsub)
  have hA₂_disj : Disjoint (triEdges A₂) (packEdges O_rem) := by
    have hsub : O_rem ⊆ O.erase R₂ := by
      intro S hS
      simp only [O_rem, Finset.mem_erase] at hS
      exact Finset.mem_erase.mpr ⟨hS.2.1, hS.2.2.2⟩
    exact (outerPageOf_disjoint_O_erase hO hAb hR₂).mono_right (packEdges_mono hsub)
  have hq_disj_Orem : ∀ q R, q ∈ Qs → R ∈ ({R₁, R₂} : Finset (Finset V)) →
      ¬ Disjoint (triEdges q) (triEdges R) → ¬ Disjoint (triEdges q) (triEdges R_u) →
      Disjoint (triEdges q) (packEdges O_rem) := by
    intro q R hq hRmem hmR hmRu
    have hRG : R ∈ O := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
      rcases hRmem with rfl | rfl
      · exact pairedRoots_subset O A hR₁
      · exact pairedRoots_subset O A hR₂
    have hRneRu : R ≠ R_u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
      rcases hRmem with rfl | rfl
      · exact hRu_ne1.symm
      · exact hRu_ne2.symm
    obtain ⟨S₁, _, S₂, _, hSne, _, _, hSall⟩ :=
      source_meets_exact_two_roots hO (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).1.card_eq (hQr q hq)
    have hpair : (R = S₁ ∧ R_u = S₂) ∨ (R = S₂ ∧ R_u = S₁) := by
      rcases hSall R hRG hmR with rfl | rfl <;> rcases hSall R_u hRu hmRu with rfl | rfl
      · exact (hRneRu rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hRneRu rfl).elim
    rw [Finset.disjoint_left]
    intro e heq heOrem
    obtain ⟨R', hR'mem, heR'⟩ := mem_packEdges_iff.mp heOrem
    simp only [O_rem, Finset.mem_erase] at hR'mem
    have hR'eq := hSall R' hR'mem.2.2.2 (fun hd => Finset.disjoint_left.mp hd heq heR')
    have hR'_notR : R' ≠ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
      rcases hRmem with rfl | rfl
      · exact hR'mem.2.2.1
      · exact hR'mem.2.1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hR'eq with rfl | rfl
      · exact hR'_notR rfl
      · exact hR'mem.1 rfl
    · rcases hR'eq with rfl | rfl
      · exact hR'mem.1 rfl
      · exact hR'_notR rfl
  have hq₁_disj : Disjoint (triEdges q₁) (packEdges O_rem) :=
    hq_disj_Orem q₁ R₁ hq₁ (by simp) hm1 hmu1
  have hq₂_disj : Disjoint (triEdges q₂) (packEdges O_rem) :=
    hq_disj_Orem q₂ R₂ hq₂ (by simp) hm2 hmu2
  have hd_A1_A2 : Disjoint (triEdges A₁) (triEdges A₂) := hA.2 hA₁ hA₂ hA₁₂_ne
  have hd_q1_q2 : Disjoint (triEdges q₁) (triEdges q₂) := hQ.2 hq₁ hq₂ hqne
  have hd_q1_A1 : Disjoint (triEdges q₁) (triEdges A₁) :=
    hq₁A.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₁, hA₁, he⟩)
  have hd_q1_A2 : Disjoint (triEdges q₁) (triEdges A₂) :=
    hq₁A.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₂, hA₂, he⟩)
  have hd_q2_A1 : Disjoint (triEdges q₂) (triEdges A₁) :=
    hq₂A.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₁, hA₁, he⟩)
  have hd_q2_A2 : Disjoint (triEdges q₂) (triEdges A₂) :=
    hq₂A.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₂, hA₂, he⟩)
  -- Build O' = insert q₁ (insert q₂ (insert A₁ (insert A₂ O_rem)))
  have hO1 : IsTrianglePacking G (insert A₂ O_rem) := hO_rem_pack.insert (hA.1 A₂ hA₂) hA₂_disj
  have hA1_O1 : Disjoint (triEdges A₁) (packEdges (insert A₂ O_rem)) := by
    rw [packEdges_insert, Finset.disjoint_union_right]; exact ⟨hd_A1_A2, hA₁_disj⟩
  have hO2 : IsTrianglePacking G (insert A₁ (insert A₂ O_rem)) := hO1.insert (hA.1 A₁ hA₁) hA1_O1
  have hq2_O2 : Disjoint (triEdges q₂) (packEdges (insert A₁ (insert A₂ O_rem))) := by
    rw [packEdges_insert, packEdges_insert, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hd_q2_A1, hd_q2_A2, hq₂_disj⟩
  have hO3 : IsTrianglePacking G (insert q₂ (insert A₁ (insert A₂ O_rem))) :=
    hO2.insert hq₂G hq2_O2
  have hq1_O3 : Disjoint (triEdges q₁) (packEdges (insert q₂ (insert A₁ (insert A₂ O_rem)))) := by
    rw [packEdges_insert, packEdges_insert, packEdges_insert,
      Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hd_q1_q2, hd_q1_A1, hd_q1_A2, hq₁_disj⟩
  have hO4 : IsTrianglePacking G (insert q₁ (insert q₂ (insert A₁ (insert A₂ O_rem)))) :=
    hO3.insert hq₁G hq1_O3
  have hnA2 : A₂ ∉ O_rem := notMem_of_disjoint_packEdges (hA.1 A₂ hA₂).card_eq hA₂_disj
  have hnA1 : A₁ ∉ insert A₂ O_rem := notMem_of_disjoint_packEdges (hA.1 A₁ hA₁).card_eq hA1_O1
  have hnq2 : q₂ ∉ insert A₁ (insert A₂ O_rem) := notMem_of_disjoint_packEdges hq₂G.card_eq hq2_O2
  have hnq1 : q₁ ∉ insert q₂ (insert A₁ (insert A₂ O_rem)) :=
    notMem_of_disjoint_packEdges hq₁G.card_eq hq1_O3
  have hR₁O : R₁ ∈ O := pairedRoots_subset O A hR₁
  have hR₂O : R₂ ∈ O := pairedRoots_subset O A hR₂
  have hR2_e1 : R₂ ∈ O.erase R₁ := Finset.mem_erase.mpr ⟨hRne.symm, hR₂O⟩
  have hRu_e2 : R_u ∈ (O.erase R₁).erase R₂ :=
    Finset.mem_erase.mpr ⟨hRu_ne2, Finset.mem_erase.mpr ⟨hRu_ne1, hRu⟩⟩
  have hOcard_ge : 3 ≤ O.card := by
    have hsub : ({R₁, R₂, R_u} : Finset (Finset V)) ⊆ O := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
    · exact hc
    · simp [hRu_ne2.symm]
    · simp [hRne, hRu_ne1.symm]
  have hle := hO_max _ hO4
  rw [Finset.card_insert_of_notMem hnq1, Finset.card_insert_of_notMem hnq2,
    Finset.card_insert_of_notMem hnA1, Finset.card_insert_of_notMem hnA2,
    Finset.card_erase_of_mem hRu_e2, Finset.card_erase_of_mem hR2_e1,
    Finset.card_erase_of_mem hR₁O] at hle
  omega
