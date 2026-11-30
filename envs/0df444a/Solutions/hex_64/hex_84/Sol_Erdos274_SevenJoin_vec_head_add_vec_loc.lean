-- Prove2me | solution 1 for Erdos274.SevenJoin.vec_head_add_vec_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:36.776403+00:00
-- url     : https://prove2.me/submissions/8390cb2f-b35b-4a15-a7f4-887918ceec36

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_d8.hex_1e.Thm_Erdos274_SevenJoin_loc_dvd_card
public import Theorems.hex_78.hex_6b.Thm_Erdos274_SevenJoin_head_dvd_index
public import Theorems.hex_21.hex_71.Thm_Erdos274_SevenJoin_index_eq_head_mul_loc
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_78.hex_59.Thm_Erdos274_DivisorWeight_vec_mul


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
namespace Erdos274.SevenJoin
theorem _root_.solution (hsm : Smooth q (Nat.card G)) (j : κ) :
    vec q (head C F j) + vec q (loc C F j) = vec q ((C.parts j).index) := by
  have hsmh : Smooth q (head C F j) :=
    (hsm.of_dvd F.index_dvd_card).of_dvd (head_dvd_index C F j)
  have hsml : Smooth q (loc C F j) := hsm.of_dvd (loc_dvd_card C F j)
  rw [index_eq_head_mul_loc C F j, vec_mul hsmh.1 hsml.1]
end Erdos274.SevenJoin
