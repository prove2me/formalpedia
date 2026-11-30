-- Prove2me | solution 1 for Erdos274.SevenJoin.card_inf_mul_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:12.826861+00:00
-- url     : https://prove2.me/submissions/f5694674-37a9-477e-8661-40e702bbf589

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.SevenJoin
theorem _root_.solution (j : κ) :
    Nat.card (C.parts j ⊓ F : Subgroup G) * loc C F j = Nat.card F := by
  have h := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup G) (C.parts j) F
  rwa [bot_inf_eq, Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h
end Erdos274.SevenJoin
