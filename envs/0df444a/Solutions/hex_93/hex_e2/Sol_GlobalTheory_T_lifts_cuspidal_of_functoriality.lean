-- Prove2me | solution 1 for GlobalTheory.T.lifts_cuspidal_of_functoriality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T14:18:02.09526+00:00
-- url     : https://prove2.me/submissions/0a132ea2-40a0-451f-ad4a-3dd1a475546f

import Mathlib
import Definitions.hex_1b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctoriality
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctorialityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_0d.hex_a6.Thm_GlobalTheory_PairLift_liftsCuspidal_of_classicalTheorems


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal := by
  first | exact @GlobalTheory.PairLift.liftsCuspidal_of_classicalTheorems | exact GlobalTheory.PairLift.liftsCuspidal_of_classicalTheorems | (intros; apply GlobalTheory.PairLift.liftsCuspidal_of_classicalTheorems <;> assumption)
end _root_.GlobalTheory.T
