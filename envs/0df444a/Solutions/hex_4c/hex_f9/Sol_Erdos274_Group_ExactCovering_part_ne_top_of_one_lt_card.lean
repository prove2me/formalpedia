-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.part_ne_top_of_one_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:07.415312+00:00
-- url     : https://prove2.me/submissions/cac1762a-1f68-48af-916d-261e232acb7c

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
theorem _root_.solution (hι : 1 < Fintype.card ι) (i : ι) :
    P.parts i ≠ ⊤ := by
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨x, hxj⟩ := P.coset_nonempty j
  intro hi
  have hxi : x ∈ P.reps i • (P.parts i : Set G) := by
    rw [hi]
    simp
  exact (Set.disjoint_left.mp
    (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hji.symm)) hxi hxj
end Erdos274.Group.ExactCovering
