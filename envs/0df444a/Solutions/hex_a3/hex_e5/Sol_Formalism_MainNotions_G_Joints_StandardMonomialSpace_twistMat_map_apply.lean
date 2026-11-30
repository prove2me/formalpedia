-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_map_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:18.530774+00:00
-- url     : https://prove2.me/submissions/6be96844-e194-4714-ac19-58d0840c6dce

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_f4.hex_18.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistMat_map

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
theorem _root_.solution (f : R →+* R') (n : ℕ) (j : Fin n) (k : ℤ) (a b : Fin n) :
    lMap f n (twistMat R n j k a b) = twistMat R' n j k a b := by
  rw [← twistMat_map f]; rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
