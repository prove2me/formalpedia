-- Prove2me | solution 1 for Erdos274.QuotientShadow.sz_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:56.95088+00:00
-- url     : https://prove2.me/submissions/528e58f8-547e-4bb8-8307-0e91557c3de1

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_8d.hex_2f.Thm_Erdos274_QuotientShadow_card_eq_mul_sz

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
theorem _root_.solution (j : ι) : 0 < sz C F j := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have := card_eq_mul_sz C F j
  rw [h, mul_zero] at this
  exact Nat.card_pos.ne' this
end Erdos274.QuotientShadow
