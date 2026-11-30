-- Prove2me | solution 1 for Erdos274.preimage_mk_singleton_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:09.0945+00:00
-- url     : https://prove2.me/submissions/3056e306-19fa-4624-9c04-a3b1a3583479

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution (Q : Subgroup G) (z : G) :
    (QuotientGroup.mk ⁻¹' {(z : G ⧸ Q)} : Set G) = z • (Q : Set G) := by
  change {x : G | (x : G ⧸ Q) = (z : G ⧸ Q)} = z • (Q : Set G)
  exact QuotientGroup.eq_class_eq_leftCoset Q z
end Erdos274
