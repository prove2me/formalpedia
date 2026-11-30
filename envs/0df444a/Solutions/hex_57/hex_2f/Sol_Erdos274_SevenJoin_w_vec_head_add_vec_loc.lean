-- Prove2me | solution 1 for Erdos274.SevenJoin.w_vec_head_add_vec_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:19.971987+00:00
-- url     : https://prove2.me/submissions/0cfe53b9-66e9-4568-9664-8db63201ccf0

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_64.hex_84.Thm_Erdos274_SevenJoin_vec_head_add_vec_loc
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_0c.hex_a0.Thm_Erdos274_DivisorWeight_w_vec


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
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
namespace Erdos274.SevenJoin
theorem _root_.solution [Fintype ι] (hsm : Smooth q (Nat.card G)) (j : κ) :
    w (ratio q) (vec q (head C F j) + vec q (loc C F j)) =
      ((((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [vec_head_add_vec_loc C F hsm j, w_vec hq hqi (hsm.of_dvd (C.parts j).index_dvd_card)]
end Erdos274.SevenJoin
