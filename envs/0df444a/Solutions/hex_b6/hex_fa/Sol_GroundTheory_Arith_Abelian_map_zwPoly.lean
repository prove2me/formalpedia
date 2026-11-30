-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_zwPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:19:12.064056+00:00
-- url     : https://prove2.me/submissions/a6542409-0f70-491a-ad88-9fc329506173

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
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
variable {A : Type*} [CommRing A]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {B : Type*} [CommRing B] (f : A →+* B) (W : WeierstrassCurve A) (z w : A) :
    f (zwPoly W z w) = zwPoly (W.map f) (f z) (f w) := by
  simp [zwPoly]
end GroundTheory.Arith.Abelian
