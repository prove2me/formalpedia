-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_secantA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:10:04.373079+00:00
-- url     : https://prove2.me/submissions/90336772-d4f0-41c0-b527-9bf87680c88a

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
theorem _root_.solution {B : Type*} [CommRing B] (f : A →+* B) (l n : A) :
    f (secantA V l n) = secantA (V.map f) (f l) (f n) := by simp [secantA, map_ofNat]
end GroundTheory.Arith.Abelian
