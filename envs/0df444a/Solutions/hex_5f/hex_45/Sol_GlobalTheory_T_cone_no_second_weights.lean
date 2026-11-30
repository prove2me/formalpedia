-- Prove2me | solution 1 for GlobalTheory.T.cone_no_second_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:40.771683+00:00
-- url     : https://prove2.me/submissions/dd7acb4b-282d-4e3c-a2f2-7d433e84c885

import Mathlib
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_de.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeightsStatement
import Theorems.hex_f5.hex_f3.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_cone_weight_not_in_second


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.ConeWeightsNotSecondType := by
  first | exact @GlobalTheory.CompanionTheory.ConeSecondWeights.cone_weight_not_in_second | exact GlobalTheory.CompanionTheory.ConeSecondWeights.cone_weight_not_in_second | (intros; apply GlobalTheory.CompanionTheory.ConeSecondWeights.cone_weight_not_in_second <;> assumption)
end _root_.GlobalTheory.T
