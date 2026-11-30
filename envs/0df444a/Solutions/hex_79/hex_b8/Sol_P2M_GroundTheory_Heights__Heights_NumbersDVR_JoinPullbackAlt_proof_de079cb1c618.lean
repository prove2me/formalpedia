-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_proof_de079cb1c618
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:19.498174+00:00
-- url     : https://prove2.me/submissions/cea9d7e2-3070-47a1-9506-ac8cadef0d2f

import Mathlib
import Definitions.hex_ce.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerRest
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Theorems.hex_75.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_isPull_pullBundle_d14b7040c247
import Theorems.hex_26.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_sameGeneric_pullBundle_97b321ff5bf2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing div_mem_chartRing exists_pow_mul_mem_chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg joinCoord restrictChart IsPull SameGeneric)
open JoinPullbackAlt
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace JoinPullbackAlt
theorem _root_.solution : JoinPullbackAlt.Statement := by
  intro O _ _ _ Ω _ _ K _ ι _ x K' _ ι' _ z N V _ _ E E' hE
  exact ⟨pullBundle O x z E, pullBundle O x z E', isPull_pullBundle O x z E, isPull_pullBundle O x z E',
    sameGeneric_pullBundle O x z E E' hE⟩
end JoinPullbackAlt
end GroundTheory.Heights₂.Heights.NumbersDVR
