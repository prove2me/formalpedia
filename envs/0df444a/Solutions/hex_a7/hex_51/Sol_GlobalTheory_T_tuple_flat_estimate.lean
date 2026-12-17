-- Prove2me | solution 1 for GlobalTheory.T.tuple_flat_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:10:06.994017+00:00
-- url     : https://prove2.me/submissions/2ec5fb5d-bfef-42e8-8bc1-55646fe0dbf6

import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceBoundTupleStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_8e.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealTwLe
import Definitions.hex_45.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FlatStHolds
import Definitions.hex_08.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FlatStHoldsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6f.hex_6d.Thm_GlobalTheory_BigOn_Exp_TupLe_flatSt_holds_alt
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
theorem _root_.solution : _root_.GlobalTheory.BigOn.Exp.TupLe.FlatCondition := by
  first | exact @_root_.GlobalTheory.BigOn.Exp.TupLe.flatSt_holds_alt | exact _root_.GlobalTheory.BigOn.Exp.TupLe.flatSt_holds_alt | (intros; apply _root_.GlobalTheory.BigOn.Exp.TupLe.flatSt_holds_alt <;> assumption)
end _root_.GlobalTheory.T
