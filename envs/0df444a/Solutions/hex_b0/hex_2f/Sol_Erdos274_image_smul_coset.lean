-- Prove2me | solution 1 for Erdos274.image_smul_coset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:19.029063+00:00
-- url     : https://prove2.me/submissions/ff462e02-aa2c-4c91-96da-6ef3b8300afc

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
variable {G' : Type*} [Group G']
omit [Finite G]
namespace Erdos274
theorem _root_.solution (f : G →* G') (x : G) (L : Subgroup G) :
    f '' (x • (L : Set G)) = f x • ((L.map f : Subgroup G') : Set G') := by
  rw [Set.image_smul_distrib, Subgroup.coe_map]
end Erdos274
