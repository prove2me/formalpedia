-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.constantCoeff_addIntercept
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:20:38.586188+00:00
-- url     : https://prove2.me/submissions/a2324a4c-1468-4473-b314-290a87db5e83

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_93.hex_97.Thm_GroundTheory_Arith_Abelian_constantCoeff_wAt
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
theorem _root_.solution : MvPowerSeries.constantCoeff (addIntercept W) = 0 := by
  simp [addIntercept, constantCoeff_wAt W (MvPowerSeries.constantCoeff_X (R := R) (0 : Fin 2))]
end GroundTheory.Arith.Abelian
