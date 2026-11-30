-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.zwPoly_formalW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:41.777288+00:00
-- url     : https://prove2.me/submissions/b30b34b7-7034-4e07-820a-7b84351b132c

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_6e.hex_98.Thm_GroundTheory_Arith_Abelian_formalW_eq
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
theorem _root_.solution : zwPoly (W.map C) X (formalW W) = 0 := by
  rw [zwPoly, sub_eq_zero]
  conv_rhs => rw [formalW_eq]
  simp
end GroundTheory.Arith.Abelian
