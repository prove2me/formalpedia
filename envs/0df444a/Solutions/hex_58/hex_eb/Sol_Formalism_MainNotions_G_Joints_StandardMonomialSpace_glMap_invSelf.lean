-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_invSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:10.118945+00:00
-- url     : https://prove2.me/submissions/293825a6-67db-4cd3-9d1d-a93675955fa3

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_9f.hex_22.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_glMap_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R R' : Type} [CommRing R] [CommRing R']
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (f : R →+* R') (n : ℕ) :
    glMap f n (IsLocalization.Away.invSelf (genMat R n).det) = IsLocalization.Away.invSelf (genMat R' n).det := by
  have h1 : algebraMap _ (GLCoord R' n) (genMat R' n).det *
      glMap f n (IsLocalization.Away.invSelf (genMat R n).det) = 1 := by
    have e : algebraMap _ (GLCoord R' n) (genMat R' n).det = glMap f n (algebraMap _ _ (genMat R n).det) := by
      rw [glMap_algebraMap, genMat_det_map]
    rw [e, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : algebraMap _ (GLCoord R' n) (genMat R' n).det *
      (IsLocalization.Away.invSelf (genMat R' n).det : GLCoord R' n) = 1 := IsLocalization.Away.mul_invSelf _
  calc glMap f n (IsLocalization.Away.invSelf (genMat R n).det)
      = glMap f n (IsLocalization.Away.invSelf (genMat R n).det) * (algebraMap _ (GLCoord R' n) (genMat R' n).det *
      (IsLocalization.Away.invSelf (genMat R' n).det : GLCoord R' n)) := by rw [h2, mul_one]
    _ = (algebraMap _ (GLCoord R' n) (genMat R' n).det *
      glMap f n (IsLocalization.Away.invSelf (genMat R n).det)) * IsLocalization.Away.invSelf (genMat R' n).det := by ring
    _ = _ := by rw [h1, one_mul]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
