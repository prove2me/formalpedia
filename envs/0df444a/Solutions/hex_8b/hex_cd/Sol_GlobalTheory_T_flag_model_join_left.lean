-- Prove2me | solution 1 for GlobalTheory.T.flag_model_join_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:03:09.840331+00:00
-- url     : https://prove2.me/submissions/7810db3d-1026-4ca3-914d-01a4726e642d

import Mathlib
import Definitions.hex_29.hex_62.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagModelJoinLeft
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSub
import Definitions.hex_ee.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagModelJoinLeftStatement
import Theorems.hex_56.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinLeft_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinLeftAlt.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinLeft.main | exact GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinLeft.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.FlagModelJoinLeft.main <;> assumption)
end _root_.GlobalTheory.T
