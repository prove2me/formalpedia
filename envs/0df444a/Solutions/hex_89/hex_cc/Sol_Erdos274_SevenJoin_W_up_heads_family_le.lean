-- Prove2me | solution 1 for Erdos274.SevenJoin.W_up_heads_family_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:16.437721+00:00
-- url     : https://prove2.me/submissions/1c129704-0298-4bb3-8aa9-6c15f98ab94d

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_78.hex_6b.Thm_Erdos274_SevenJoin_head_dvd_index
public import Theorems.hex_3f.hex_bd.Thm_Erdos274_SevenJoin_index_div_head
public import Theorems.hex_60.hex_3f.Thm_Erdos274_SevenJoin_coe_div_nat
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_34.hex_f0.Thm_Erdos274_DivisorWeight_W_up_heads_le
public import Theorems.hex_42.hex_eb.Thm_Erdos274_QuotientShadow_divisorMass_le_ncard_shadows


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
theorem _root_.solution [Fintype ι] [Group.IsSolvable G] (hsm : Smooth q (Nat.card G))
    (T : Finset κ) :
    W (ratio q) (up (((T.image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * (((((⋃ j ∈ T, shadow C F j).ncard : ℝ≥0) / F.index : ℝ≥0)) :
          ℝ≥0∞) := by
  classical
  have hH : ∀ h ∈ T.image (head C F), h ∣ F.index := by
    intro h hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
    exact head_dvd_index C F j
  have himg : (T.image (head C F)).image (F.index / ·) = T.image (sz C F) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ ↦ index_div_head C F j
  have hμ := divisorMass_le_ncard_shadows C F T
  rw [← himg] at hμ
  refine (W_up_heads_le hq hqi (hsm.of_dvd F.index_dvd_card) _ hH hμ).trans (le_of_eq ?_)
  rw [coe_div_nat _ _ F.index_ne_zero_of_finite, mul_div_assoc]
end Erdos274.SevenJoin
