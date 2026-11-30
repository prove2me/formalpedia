-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.eq_of_zwPoly_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:32.453431+00:00
-- url     : https://prove2.me/submissions/39907065-da1e-4760-9a81-592784aefb68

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
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {z w w' : A} (h : zwPoly V z w = 0) (h' : zwPoly V z w' = 0)
    (hu : IsUnit (1 - (V.a₁ * z + V.a₂ * z ^ 2 + V.a₃ * (w + w') + V.a₄ * z * (w + w') +
      V.a₆ * (w ^ 2 + w * w' + w' ^ 2)))) : w = w' := by
  have e : (w - w') * (1 - (V.a₁ * z + V.a₂ * z ^ 2 + V.a₃ * (w + w') + V.a₄ * z * (w + w') +
      V.a₆ * (w ^ 2 + w * w' + w' ^ 2))) = 0 := by
    simp only [zwPoly] at h h'
    linear_combination (-1 : A) * h + h'
  rw [← sub_eq_zero]
  exact (hu.mul_left_eq_zero).1 e
end GroundTheory.Arith.Abelian
