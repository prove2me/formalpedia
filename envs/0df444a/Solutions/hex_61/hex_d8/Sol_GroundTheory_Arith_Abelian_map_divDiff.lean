-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:16.130752+00:00
-- url     : https://prove2.me/submissions/d0cc281a-e35b-4f70-a309-2d29cb5fa5c8

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_43.hex_64.Thm_GroundTheory_Arith_Abelian_coeff_divDiff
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
theorem _root_.solution {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    MvPowerSeries.map φ (divDiff f) = divDiff (PowerSeries.map φ f) := by
  ext d; simp [coeff_divDiff, MvPowerSeries.coeff_map]
end GroundTheory.Arith.Abelian
