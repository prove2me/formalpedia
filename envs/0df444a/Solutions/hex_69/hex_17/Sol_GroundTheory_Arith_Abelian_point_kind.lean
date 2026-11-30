-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.point_kind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:30.630542+00:00
-- url     : https://prove2.me/submissions/3c1ef8f6-bb41-40ad-835c-b52f8ff83e34

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_84.hex_eb.Thm_GroundTheory_Arith_Abelian_v_mul_unit_left
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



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
theorem _root_.solution {ℓ ν x y : 𝒪} (hq : q ≠ 0) (hℓ : π ∣ ℓ) (hℓe : IsUnit (ℓ + e))
    (h : y * (y + e * x) = x ^ 3 + q) (l : y = ℓ * x + ν) :
    (v y < v (y + e * x) ∧ v y = v ν ∧ v x = v ν) ∨
      (v (y + e * x) ≤ v y ∧ v (y + e * x) = min (v x) (v ν)) := by
  have hw : y + e * x = (ℓ + e) * x + ν := by rw [l]; ring
  have hwx : v ((ℓ + e) * x) = v x := v_mul_unit_left hℓe
  have hℓx : v x + 1 ≤ v (ℓ * x) := by
    rw [addVal_mul, add_comm]; exact add_le_add_left ((one_le_v_iff hπ).2 hℓ) _
  rw [hw, l]
  rcases lt_trichotomy (v x) (v ν) with hm | hm | hm
  · have hxt : v x ≠ ⊤ := hm.ne_top
    have hb : v ((ℓ + e) * x + ν) = v x := by
      rw [AddValuation.map_add_eq_of_lt_left _ (by rwa [hwx]), hwx]
    have ha : v x < v (ℓ * x + ν) := by
      have hlt : v x < v (ℓ * x) := lt_of_lt_of_le (ENat.lt_add_one_iff hxt |>.2 le_rfl) hℓx
      exact lt_of_lt_of_le (lt_min hlt hm) (AddValuation.map_add _ _ _)
    right
    rw [hb, min_eq_left hm.le]
    exact ⟨ha.le, rfl⟩
  · have hNt : v x ≠ ⊤ := by
      intro ht
      have hx0 : x = 0 := addVal_eq_top_iff.1 ht
      have hν0 : ν = 0 := addVal_eq_top_iff.1 (hm ▸ ht)
      subst hx0 hν0
      apply hq
      rw [l] at h
      simpa [eq_comm] using h
    have ha : v (ℓ * x + ν) = v ν := by
      rw [AddValuation.map_add_eq_of_lt_right]
      rw [← hm]
      exact lt_of_lt_of_le (ENat.lt_add_one_iff hNt |>.2 le_rfl) hℓx
    have hb : v ν ≤ v ((ℓ + e) * x + ν) := by
      have := AddValuation.map_add (addVal 𝒪) ((ℓ + e) * x) ν
      rwa [hwx, hm, min_self] at this
    rcases eq_or_lt_of_le hb with hb' | hb'
    · right
      rw [← hb', ha, hm, min_self]
      exact ⟨le_rfl, rfl⟩
    · left
      rw [ha]
      exact ⟨hb', rfl, hm⟩
  · have hb : v ((ℓ + e) * x + ν) = v ν := by
      rw [AddValuation.map_add_eq_of_lt_right _ (by rwa [hwx])]
    have ha : v (ℓ * x + ν) = v ν := by
      rw [AddValuation.map_add_eq_of_lt_right]
      exact lt_of_lt_of_le hm (le_trans le_self_add hℓx)
    right
    rw [hb, ha, min_eq_right hm.le]
    exact ⟨le_rfl, rfl⟩
end GroundTheory.Arith.Abelian
