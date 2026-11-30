-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:54:46.117185+00:00
-- url     : https://prove2.me/submissions/3410f450-bea1-4434-9178-c8598de87714

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
theorem _root_.solution (f : R →+* R') (n : ℕ) (x : MvPolynomial (Fin n × Fin n) R) :
    glMap f n (algebraMap _ (GLCoord R n) x) = algebraMap _ (GLCoord R' n) (MvPolynomial.map f x) := by
  unfold glMap
  exact IsLocalization.map_eq _ _
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
