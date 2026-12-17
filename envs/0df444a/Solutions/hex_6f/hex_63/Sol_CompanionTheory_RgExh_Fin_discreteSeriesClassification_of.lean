-- Prove2me | solution 1 for CompanionTheory.RgExh.Fin.discreteSeriesClassification_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:22.58975+00:00
-- url     : https://prove2.me/submissions/e38e263b-ff26-4d7b-9c9a-e0d6223ccb5f

import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesDetSqrtCoverOfUnitaryClassificatioStatement
import Definitions.hex_ce.hex_8f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ClassLit
import Theorems.hex_fa.hex_66.Thm_CompanionTheory_RgExh_Fin_dsClass_of
import Theorems.hex_02.hex_7f.Thm_GlobalTheory_Published_discreteSeriesClassification_iff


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
theorem _root_.solution (hX : GlobalTheory.Dec.DSExhaust) : GlobalTheory.Published.DiscreteSeriesClassification :=
  GlobalTheory.Published.discreteSeriesClassification_iff.2 (dsClass_of hX)
end CompanionTheory.RgExh.Fin
