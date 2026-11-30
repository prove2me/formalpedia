-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.formalW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:13:54.947636+00:00
-- url     : https://prove2.me/submissions/c405df9e-7fb1-41ea-874d-7adb03718ff8

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Arith_Abelian_vStep_formalV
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
theorem _root_.solution : formalW W = X ^ 3 + C W.a₁ * X * formalW W + C W.a₂ * X ^ 2 * formalW W +
    C W.a₃ * formalW W ^ 2 + C W.a₄ * X * formalW W ^ 2 + C W.a₆ * formalW W ^ 3 := by
  conv_lhs => rw [formalW, ← vStep_formalV]
  simp only [formalW, vStep]; ring
end GroundTheory.Arith.Abelian
