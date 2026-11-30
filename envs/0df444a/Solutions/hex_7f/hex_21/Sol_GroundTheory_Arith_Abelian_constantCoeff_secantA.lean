-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.constantCoeff_secantA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:36:22.817496+00:00
-- url     : https://prove2.me/submissions/2336c255-3ecd-4128-b20a-706ff6aff4b2

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_b5.hex_b6.Thm_GroundTheory_Arith_Abelian_constantCoeff_addSlope
import Theorems.hex_a1.hex_1f.Thm_GroundTheory_Arith_Abelian_constantCoeff_addIntercept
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
theorem _root_.solution :
    MvPowerSeries.constantCoeff (secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W))
      = 0 := by
  simp [secantA, constantCoeff_addSlope, constantCoeff_addIntercept]
end GroundTheory.Arith.Abelian
