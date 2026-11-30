-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iota_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:18.613861+00:00
-- url     : https://prove2.me/submissions/852d4e63-edc3-4644-9200-609e2278f979

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_90.hex_d8.Thm_GroundTheory_Arith_Abelian_iotaN_three
import Theorems.hex_71.hex_7a.Thm_GroundTheory_Arith_Abelian_v_unit
import Theorems.hex_bb.hex_c7.Thm_GroundTheory_Arith_Abelian_v_ne_top
import Theorems.hex_79.hex_6e.Thm_GroundTheory_Arith_Abelian_v_cube
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
import Theorems.hex_a8.hex_3f.Thm_GroundTheory_Arith_Abelian_v_cube_add
import Theorems.hex_9f.hex_5a.Thm_GroundTheory_Arith_Abelian_v_sum_eq
import Theorems.hex_ad.hex_97.Thm_GroundTheory_Arith_Abelian_v_sq
import Theorems.hex_69.hex_17.Thm_GroundTheory_Arith_Abelian_point_kind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {ℓ ν x₁ y₁ x₂ y₂ x₃ y₃ : 𝒪} (hq : q ≠ 0) (hℓ : π ∣ ℓ)
    (hℓe : IsUnit (ℓ + e))
    (e₁ : y₁ * (y₁ + e * x₁) = x₁ ^ 3 + q) (e₂ : y₂ * (y₂ + e * x₂) = x₂ ^ 3 + q)
    (e₃ : y₃ * (y₃ + e * x₃) = x₃ ^ 3 + q)
    (dx₁ : π ∣ x₁) (dx₂ : π ∣ x₂) (dx₃ : π ∣ x₃) (dy₁ : π ∣ y₁)
    (l₁ : y₁ = ℓ * x₁ + ν) (l₂ : y₂ = ℓ * x₂ + ν) (l₃ : y₃ = ℓ * x₃ + ν)
    (hv3 : x₁ * x₂ * x₃ = ν ^ 2 - q)
    (hvw : (y₁ + e * x₁) * (y₂ + e * x₂) * (y₃ + e * x₃) = ν ^ 3 - (ℓ + e) ^ 3 * q) :
    iotaN (v q).toNat (v y₁) (v (y₁ + e * x₁)) + iotaN (v q).toNat (v y₂) (v (y₂ + e * x₂)) +
      iotaN (v q).toNat (v y₃) (v (y₃ + e * x₃)) = 0 := by
  have hn : v q = ((v q).toNat : ℕ∞) := (ENat.natCast_toNat (v_ne_top hq)).symm
  set n := (v q).toNat
  have hN : 1 ≤ v ν := by
    rw [one_le_v_iff hπ]
    have : ν = y₁ - ℓ * x₁ := by rw [l₁]; ring
    rw [this]; exact dvd_sub dy₁ (dvd_mul_of_dvd_left hℓ _)
  have sA : ∀ {x y : 𝒪}, y * (y + e * x) = x ^ 3 + q →
      (v y < v (y + e * x) ∧ v y = v ν ∧ v x = v ν) ∨
        (v (y + e * x) ≤ v y ∧ v (y + e * x) = min (v x) (v ν)) →
      v y < v (y + e * x) → (n : ℕ∞) < 3 * v ν → v y + v (y + e * x) = n := by
    intro x y h c hlt hn3
    rcases c with ⟨-, -, hx⟩ | ⟨hle, -⟩
    · rw [v_sum_eq h, (v_cube_add x q).2.1 (by rw [hx, hn]; exact hn3), hn]
    · exact absurd hle (not_le.2 hlt)
  have k₁ := point_kind hπ hq hℓ hℓe e₁ l₁
  have k₂ := point_kind hπ hq hℓ hℓe e₂ l₂
  have k₃ := point_kind hπ hq hℓ hℓe e₃ l₃
  refine iotaN_three hN k₁ k₂ k₃ ((one_le_v_iff hπ).2 dx₁) ((one_le_v_iff hπ).2 dx₂)
    ((one_le_v_iff hπ).2 dx₃) (sA e₁ k₁) (sA e₂ k₂) (sA e₃ k₃) ?_ ?_
  · intro h2
    rw [← addVal_mul, ← addVal_mul, hv3, sub_eq_add_neg,
      AddValuation.map_add_eq_of_lt_left _ (by rwa [AddValuation.map_neg, v_sq, ← two_mul, hn]),
      v_sq, two_mul]
  · rw [← addVal_mul, ← addVal_mul, hvw]
    have hq3 : v ((ℓ + e) ^ 3 * q) = n := by
      rw [addVal_mul, show (ℓ + e) ^ 3 = (ℓ + e) ^ 3 by rfl, v_unit (hℓe.pow 3), zero_add, hn]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left _ (by rwa [AddValuation.map_neg, hq3,
        v_cube]), v_cube]
    · rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right _ (by rwa [AddValuation.map_neg, hq3,
        v_cube]), AddValuation.map_neg, hq3]
    · have := AddValuation.map_sub (addVal 𝒪) (ν ^ 3) ((ℓ + e) ^ 3 * q)
      rwa [v_cube, hq3, h, min_self] at this
end GroundTheory.Arith.Abelian
