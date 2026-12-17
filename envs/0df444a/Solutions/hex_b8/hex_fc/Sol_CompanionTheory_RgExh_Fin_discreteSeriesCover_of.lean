-- Prove2me | solution 1 for CompanionTheory.RgExh.Fin.discreteSeriesCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:11:06.701416+00:00
-- url     : https://prove2.me/submissions/55ad6a72-6b09-4b78-8003-31f39f55c0b0

import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesDetSqrtCoverOfUnitaryClassificatioStatement
import Definitions.hex_ce.hex_8f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ClassLit
import Theorems.hex_6f.hex_63.Thm_CompanionTheory_RgExh_Fin_discreteSeriesClassification_of
import Theorems.hex_02.hex_78.Thm_GlobalTheory_T_discreteSeries_detSqrtCover_of_unitary_classification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Fin
namespace CompanionTheory.RgExh.Fin
theorem _root_.solution (hX : GlobalTheory.Dec.DSExhaust) : GlobalTheory.Published.DiscreteSeriesCover :=
  GlobalTheory.T.discreteSeries_detSqrtCover_of_unitary_classification (discreteSeriesClassification_of hX)
end CompanionTheory.RgExh.Fin
