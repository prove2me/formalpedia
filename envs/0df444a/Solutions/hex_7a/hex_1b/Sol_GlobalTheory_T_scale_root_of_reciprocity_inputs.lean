-- Prove2me | solution 1 for GlobalTheory.T.scale_root_of_reciprocity_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T04:59:44.769807+00:00
-- url     : https://prove2.me/submissions/decc1e61-adea-4191-83ee-f2eabfa6fabb

import Definitions.hex_5b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleRootOfPrintStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ad.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootAltBis
import Definitions.hex_d5.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootOfPrint
import Definitions.hex_25.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootOfPrintStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_23.Thm_GlobalTheory_BigOn_Exp_scaleRoot_of_hypothesis_alt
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
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → GlobalTheory.SerStd.SeriesRatS → _root_.GlobalTheory.BigOn.Exp.ScaleRootAltBis := by
  first | exact @_root_.GlobalTheory.BigOn.Exp.scaleRoot_of_hypothesis_alt | exact _root_.GlobalTheory.BigOn.Exp.scaleRoot_of_hypothesis_alt | (intros; apply _root_.GlobalTheory.BigOn.Exp.scaleRoot_of_hypothesis_alt <;> assumption)
end _root_.GlobalTheory.T
