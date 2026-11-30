-- Prove2me | solution 1 for Erdos274.QuotientShadow.card_eq_mul_sz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:36.156675+00:00
-- url     : https://prove2.me/submissions/03661c03-2d99-4dde-b0d2-6e6e228d8214

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_c4.hex_85.Thm_Erdos274_NormaliserSlice_card_eq_mul_ncard_hits


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
namespace Erdos274.QuotientShadow
theorem _root_.solution (j : ι) :
    Nat.card (C.parts j) = Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j :=
  card_eq_mul_ncard_hits C F j
end Erdos274.QuotientShadow
