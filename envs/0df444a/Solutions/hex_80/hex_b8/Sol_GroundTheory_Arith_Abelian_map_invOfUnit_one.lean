-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_invOfUnit_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:19:04.457445+00:00
-- url     : https://prove2.me/submissions/82284051-97e2-451c-a1f6-2a2b1b6613e3

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_de.hex_0d.Thm_GroundTheory_Arith_Abelian_mul_invOfUnit_one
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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {σ : Type*} {S : Type*} [CommRing S] (f : R →+* S)
    {φ : MvPowerSeries σ R} (h : MvPowerSeries.constantCoeff φ = 1) :
    MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) =
      MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1 := by
  have h1 : MvPowerSeries.map f φ * MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) = 1 := by
    rw [← map_mul, mul_invOfUnit_one h, map_one]
  have h2 : MvPowerSeries.map f φ * MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1 = 1 :=
    mul_invOfUnit_one (by simp [h])
  calc _ = MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) *
        (MvPowerSeries.map f φ * MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1) := by
        rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm _ (MvPowerSeries.map f φ), h1, one_mul]
end GroundTheory.Arith.Abelian
