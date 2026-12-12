-- Prove2me | solution 1 for GlobalTheory.T.tupLe_traceSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:11:38.515106+00:00
-- url     : https://prove2.me/submissions/45d3d8ea-893e-4fdf-8f45-d57c0eee9e51

import Definitions.hex_6d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundTupleStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_8e.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealTwLe
import Definitions.hex_00.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TraceSt
import Definitions.hex_1f.hex_2b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TraceStStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1f.hex_e0.Thm_GlobalTheory_BigOn_Exp_TupLe_traceSt_alt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.BigOn.Exp.TupLe.TraceCondition := by
  first | exact @_root_.GlobalTheory.BigOn.Exp.TupLe.traceSt_alt | exact _root_.GlobalTheory.BigOn.Exp.TupLe.traceSt_alt | (intros; apply _root_.GlobalTheory.BigOn.Exp.TupLe.traceSt_alt <;> assumption)
end _root_.GlobalTheory.T
