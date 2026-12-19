-- Prove2me | solution 1 for GlobalTheory.T.finite_and_infinite_scalar_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:18:28.369107+00:00
-- url     : https://prove2.me/submissions/b3e88951-1930-47f4-9c7c-ee9ba3853b65

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBoundsStatement
import Definitions.hex_0e.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FiniteInfiniteScalarBounds
import Theorems.hex_1b.hex_6a.Thm_GlobalTheory_ScalAA_finScalK_and_infScalK_of_theta_inputs
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → FinScalK ∧ InfScalK := by
  first | exact @_root_.GlobalTheory.ScalAA.finScalK_and_infScalK_of_theta_inputs | exact _root_.GlobalTheory.ScalAA.finScalK_and_infScalK_of_theta_inputs | (intros; apply _root_.GlobalTheory.ScalAA.finScalK_and_infScalK_of_theta_inputs <;> assumption)
end _root_.GlobalTheory.T
