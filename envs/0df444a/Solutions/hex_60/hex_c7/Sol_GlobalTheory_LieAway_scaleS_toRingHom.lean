-- Prove2me | solution 1 for GlobalTheory.LieAway.scaleS_toRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:57.313208+00:00
-- url     : https://prove2.me/submissions/53efeee8-0701-43d6-86b6-fc928d417b85

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6d.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scaleS_fst
import Theorems.hex_36.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scaleS_snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R]
namespace GlobalTheory.LieAway
theorem _root_.solution (c : R) : (Chart.scaleS (S := R) c).toRingHom = epsScaleR c := by
  refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
  · simp [Chart.scaleS_fst, epsScaleR]
  · simp [Chart.scaleS_snd, epsScaleR]
end GlobalTheory.LieAway
