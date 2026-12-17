-- Prove2me | solution 1 for GlobalTheory.T.covering_gram_matrix_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:27.035742+00:00
-- url     : https://prove2.me/submissions/05902c2a-2805-4926-b0d9-0cf95ab3f9a8

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_24.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramBoundStatement
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramBoundStatementStatement
import Definitions.hex_0b.hex_e3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringGramMatrixOfLocalTraces
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_CovTop_covering_gram_matrix_of_local_traces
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
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram := by
  first | exact @_root_.GlobalTheory.CovTop.covering_gram_matrix_of_local_traces | exact _root_.GlobalTheory.CovTop.covering_gram_matrix_of_local_traces | (intros; apply _root_.GlobalTheory.CovTop.covering_gram_matrix_of_local_traces <;> assumption)
end _root_.GlobalTheory.T
