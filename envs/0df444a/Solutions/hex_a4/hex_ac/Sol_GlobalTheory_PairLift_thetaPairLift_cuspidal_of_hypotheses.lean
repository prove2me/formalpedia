-- Prove2me | solution 1 for GlobalTheory.PairLift.thetaPairLift_cuspidal_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:44:24.545373+00:00
-- url     : https://prove2.me/submissions/426cac4c-0650-4bf9-958a-f29140b94e18

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_1b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctoriality
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctorialityStatement
import Definitions.hex_8e.hex_0c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaPairLiftCuspidalOfHypotheses
import Theorems.hex_d3.hex_0a.Thm_GlobalTheory_PairLift_liftsCuspidal_of_functoriality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PairLift
namespace GlobalTheory.PairLift
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal := fun h =>
  liftsCuspidal_of_functoriality h.discreteSeriesCover h.harishChandraModules h.cuspRapidDecay h.casselmanWallach
end GlobalTheory.PairLift
