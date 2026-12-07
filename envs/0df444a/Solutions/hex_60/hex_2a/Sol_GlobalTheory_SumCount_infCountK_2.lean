-- Prove2me | solution 2 for GlobalTheory.SumCount.infCountK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:58:14.989113+00:00
-- url     : https://prove2.me/submissions/9cc9e11d-e638-4c3c-ba27-4179e3ec18f0

import Mathlib
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfCountAtOf
import Definitions.hex_74.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumCountBoundLargeDataStatement
import Definitions.hex_ee.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosineCountOfPublishedInputsStatement
import Definitions.hex_e4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorCountBoundOfCosetDepthBound
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCountOfDepth
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_SumCount_infCountK_of
import Theorems.hex_20.hex_46.Thm_GlobalTheory_T_cosine_count_of_hypotheses
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_T_datumCountBound_largeData
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_pureTensorCountBound_of_cosetDepthBound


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → DepthK → InfCountK := fun hP hD =>
  infCountK_of GlobalTheory.T.datumCountBound_largeData (GlobalTheory.T.cosine_count_of_hypotheses hP) (GlobalTheory.T.pureTensorCountBound_of_cosetDepthBound hD)
end GlobalTheory.SumCount
