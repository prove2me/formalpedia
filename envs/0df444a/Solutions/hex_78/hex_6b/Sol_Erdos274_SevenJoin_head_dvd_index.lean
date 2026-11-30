-- Prove2me | solution 1 for Erdos274.SevenJoin.head_dvd_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:51.199173+00:00
-- url     : https://prove2.me/submissions/17065475-66cd-452d-8387-1f4e5054fc7f

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_fb.hex_30.Thm_Erdos274_SevenJoin_head_mul_sz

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
variable [F.Normal]
namespace Erdos274.SevenJoin
theorem _root_.solution (j : κ) : head C F j ∣ F.index :=
  Dvd.intro _ (head_mul_sz C F j)
end Erdos274.SevenJoin
