-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_algebraMap_eq_zero_9272701f4401
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:52.625908+00:00
-- url     : https://prove2.me/submissions/35f37e3e-833b-4f69-9477-918b6dc71185

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_97.hex_52.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_zero_iff_f8eddabe7e76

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
variable {I}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {r : A} (hr : r ∈ maximalIdeal A) : algebraMap A (FibreCone I) r = 0 := by
  rw [algebraMap_fibreCone, toFC_eq_zero_iff]
  exact Ideal.mem_map_of_mem _ hr
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
