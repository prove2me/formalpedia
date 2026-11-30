-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_surjective_b7aeaa873a52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:39.100777+00:00
-- url     : https://prove2.me/submissions/85dfb51b-068e-491a-8bcd-27d3c4950a84

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution : Function.Surjective (toFC I) := Ideal.Quotient.mk_surjective
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
