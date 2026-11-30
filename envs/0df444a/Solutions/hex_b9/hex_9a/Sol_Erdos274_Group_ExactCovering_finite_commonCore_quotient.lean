-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.finite_commonCore_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:39.092094+00:00
-- url     : https://prove2.me/submissions/bfdcae57-8441-414a-b53e-8810608823ce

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
public import Theorems.hex_1c.hex_c1.Thm_Erdos274_Group_ExactCovering_commonCore_finiteIndex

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
theorem _root_.solution : Finite (G ⧸ P.commonCore) := by
  let : P.commonCore.FiniteIndex := P.commonCore_finiteIndex
  infer_instance
end Erdos274.Group.ExactCovering
