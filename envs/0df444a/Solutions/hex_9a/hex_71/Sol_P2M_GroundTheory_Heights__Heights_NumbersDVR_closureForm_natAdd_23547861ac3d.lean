-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_natAdd_23547861ac3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:26:27.567415+00:00
-- url     : https://prove2.me/submissions/e68c26cb-b7de-4f7b-a861-055514f76ac1

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {R : Type} [CommRing R] {M M' m : ℕ}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (h : MRing (bundleIdx (bundleIdx ι M) M') R) (F : Fin m → MRing ι R) (j : Fin m) :
    closureForm M M' h F (Fin.natAdd 1 j) = liftPairForm M M' (F j) := by
  simp [closureForm]
end GroundTheory.Heights₂.Heights.NumbersDVR
