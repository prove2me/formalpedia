-- Prove2me | solution 1 for GlobalTheory.T.covering_deep_level_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:23.347+00:00
-- url     : https://prove2.me/submissions/5e82eea1-9332-45d0-afe8-f607b0ce2966

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepExistenceStatement
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepExistenceStatementStatement
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsDeepCoveringLevel
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_CovTop_DeepExist_exists_deep_covering_level
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → DeepEx := by
  first | exact @_root_.GlobalTheory.CovTop.DeepExist.exists_deep_covering_level | exact _root_.GlobalTheory.CovTop.DeepExist.exists_deep_covering_level | (intros; apply _root_.GlobalTheory.CovTop.DeepExist.exists_deep_covering_level <;> assumption)
end _root_.GlobalTheory.T
