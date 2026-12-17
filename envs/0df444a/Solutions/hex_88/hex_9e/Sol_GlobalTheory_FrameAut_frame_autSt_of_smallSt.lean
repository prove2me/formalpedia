-- Prove2me | solution 1 for GlobalTheory.FrameAut.frame_autSt_of_smallSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:23:46.270114+00:00
-- url     : https://prove2.me/submissions/bb2c1131-4878-46da-b333-0684344045cb

import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphy
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SmallnessCondition
import Definitions.hex_b8.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutSt
import Definitions.hex_a0.hex_02.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutAtOfStatement
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutStOfSmallSt
import Theorems.hex_0d.hex_37.Thm_GlobalTheory_T_aut_statement_of_small_exponent_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.FrameAut
theorem _root_.solution : _root_.GlobalTheory.ExpTie.SmallnessCondition → _root_.GlobalTheory.FrameAut.AutStAlt :=
  _root_.GlobalTheory.T.aut_statement_of_small_exponent_statement
end GlobalTheory.FrameAut
