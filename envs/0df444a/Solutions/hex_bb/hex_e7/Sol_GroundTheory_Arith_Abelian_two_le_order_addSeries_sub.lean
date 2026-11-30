-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_addSeries_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:28.694131+00:00
-- url     : https://prove2.me/submissions/f1e4bcd9-5168-4447-af40-2f8189aff103

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_96.hex_5f.Thm_GroundTheory_Arith_Abelian_le_order_add_of_le
import Theorems.hex_56.hex_ed.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le_left
import Theorems.hex_ae.hex_79.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le
import Theorems.hex_d4.hex_62.Thm_GroundTheory_Arith_Abelian_two_le_order_thirdZ_add
import Theorems.hex_8b.hex_c7.Thm_GroundTheory_Arith_Abelian_one_le_order_X_add_X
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
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    (2 : ℕ∞) ≤ MvPowerSeries.order (addSeries W - (MvPowerSeries.X 0 + MvPowerSeries.X 1)) := by
  set c := MvPowerSeries.invOfUnit (negDen W) 1
  have e : addSeries W - (MvPowerSeries.X 0 + MvPowerSeries.X 1) =
      -(thirdZ W - (-MvPowerSeries.X 0 - MvPowerSeries.X 1)) * c +
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) * (c - 1) := by
    rw [addSeries]; ring
  have hc : (1 : ℕ∞) ≤ MvPowerSeries.order (c - 1) :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (by simp [c])
  rw [e]
  refine le_order_add_of_le ?_ ?_
  · rw [neg_mul, MvPowerSeries.order_neg]
    exact le_order_mul_of_le_left _ (two_le_order_thirdZ_add W)
  · calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := le_order_mul_of_le one_le_order_X_add_X hc
end GroundTheory.Arith.Abelian
