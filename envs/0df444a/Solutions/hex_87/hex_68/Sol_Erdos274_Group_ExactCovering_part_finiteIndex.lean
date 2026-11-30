-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.part_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:26.811794+00:00
-- url     : https://prove2.me/submissions/1432c06e-c7c1-4e03-b4f5-b01e3668ebb5

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Linarith
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Theorems.hex_1b.hex_07.Thm_Erdos274_Group_ExactCovering_covers_finset
public import Theorems.hex_ee.hex_e1.Thm_Erdos274_Group_ExactCovering_coset_nonempty

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (i : ι) : (P.parts i).FiniteIndex := by
  classical
  let s : Finset ι := Finset.univ.filter fun j ↦ (P.parts j).FiniteIndex
  have hs_cover : ⋃ j ∈ s, P.reps j • (P.parts j : Set G) = Set.univ := by
    simpa [s] using
      (Subgroup.leftCoset_cover_filter_FiniteIndex (P.covers_finset))
  have hpairwise :
      ((Set.univ : Set ι) ∪ (s : Set ι)).PairwiseDisjoint
        (fun j ↦ P.reps j • (P.parts j : Set G)) := by
    simpa using P.disjoint
  have hsubset :
      (⋃ j ∈ (Set.univ : Set ι), P.reps j • (P.parts j : Set G)) ⊆
        ⋃ j ∈ (s : Set ι), P.reps j • (P.parts j : Set G) := by
    rw [show (⋃ j ∈ (Set.univ : Set ι),
        P.reps j • (P.parts j : Set G)) = Set.univ by simpa using P.covers]
    rw [Finset.set_biUnion_coe, hs_cover]
  have hi : i ∈ (s : Set ι) :=
    hpairwise.subset_of_biUnion_subset_biUnion
      (fun j _ ↦ P.coset_nonempty j) hsubset (Set.mem_univ i)
  simpa [s] using hi
end Erdos274.Group.ExactCovering
