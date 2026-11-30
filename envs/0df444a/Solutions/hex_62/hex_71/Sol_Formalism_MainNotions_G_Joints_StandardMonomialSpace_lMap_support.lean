-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:46.18447+00:00
-- url     : https://prove2.me/submissions/95bc7710-7a3d-4862-8c12-8186c989da07

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_02.hex_5d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_glMap_injective
import Theorems.hex_ca.hex_66.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_coeff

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
theorem _root_.solution [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) (n : ℕ) (x : GLLaurent R n) :
    (lMap f n x).coeff.support = x.coeff.support := by
  ext k
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, lMap_coeff, Ne, Ne,
    map_eq_zero_iff _ (glMap_injective f hf n)]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
