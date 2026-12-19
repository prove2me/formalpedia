-- Prove2me | solution 1 for GlobalTheory.SumCount.archimedean_sum_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:01:06.315247+00:00
-- url     : https://prove2.me/submissions/0932e024-6dd3-4087-918a-52641adc1e5c

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCountOfDepth
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_e2.hex_e6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaKCosetCountFormula
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCountOfDepthStatement
import Definitions.hex_48.hex_4e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ArchimedeanSumCountBound
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_SumCount_infCountK_of
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_T_datumCountBound_largeData
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_pureTensorCountBound_of_cosetDepthBound
import Theorems.hex_ca.hex_c3.Thm_GlobalTheory_T_theta_kCoset_count_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.SumCount
namespace GlobalTheory.SumCount
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → DepthK → InfCountK := fun hP hD =>
  infCountK_of GlobalTheory.T.datumCountBound_largeData (_root_.GlobalTheory.T.theta_kCoset_count_formula hP) (GlobalTheory.T.pureTensorCountBound_of_cosetDepthBound hD)
end GlobalTheory.SumCount
