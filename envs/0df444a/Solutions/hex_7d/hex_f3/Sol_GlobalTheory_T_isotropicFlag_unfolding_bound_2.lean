-- Prove2me | solution 2 for GlobalTheory.T.isotropicFlag_unfolding_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:55:01.95549+00:00
-- url     : https://prove2.me/submissions/914be143-e718-4cb0-953a-1bfa254bb645

import Mathlib
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnfoldingBound
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnfoldingBoundStatement
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_FlagUnfold_unfoldBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnfoldBound := by
  first | exact @GlobalTheory.FlagUnfold.unfoldBound | exact GlobalTheory.FlagUnfold.unfoldBound | (intros; apply GlobalTheory.FlagUnfold.unfoldBound <;> assumption)
end _root_.GlobalTheory.T
