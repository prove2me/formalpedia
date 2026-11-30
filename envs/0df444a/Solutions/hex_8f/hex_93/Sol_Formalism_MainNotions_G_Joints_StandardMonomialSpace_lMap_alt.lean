-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:00.748054+00:00
-- url     : https://prove2.me/submissions/78ef060f-5b96-4e89-ab07-c271f7a56c4a

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
theorem _root_.solution (f : R →+* R') (n : ℕ) (k : ℤ) :
    lMap f n (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  unfold LaurentPolynomial.T lMap
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
