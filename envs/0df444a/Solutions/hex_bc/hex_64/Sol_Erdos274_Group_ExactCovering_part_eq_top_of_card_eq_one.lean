-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.part_eq_top_of_card_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:04.282795+00:00
-- url     : https://prove2.me/submissions/8783fce0-bc88-4977-ae76-e434227b53c2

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
theorem _root_.solution (hι : Fintype.card ι = 1) (i : ι) :
    P.parts i = ⊤ := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hι
  have hcoset : P.reps i • (P.parts i : Set G) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ ⋃ j, P.reps j • (P.parts j : Set G) := by
      rw [P.covers]
      exact Set.mem_univ x
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    simpa only [hi₀ i, hi₀ j] using hxj
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  have hg : P.reps i * g ∈ P.reps i • (P.parts i : Set G) := by
    rw [hcoset]
    exact Set.mem_univ _
  rw [mem_leftCoset_iff] at hg
  simpa using hg
end Erdos274.Group.ExactCovering
