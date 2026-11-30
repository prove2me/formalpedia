-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.absolute_l2_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:52:05.822186+00:00
-- url     : https://prove2.me/submissions/54cd61d0-f690-4b96-91dd-f9b851cd9408

import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Definitions.hex_6b.hex_24.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2Bound
import Theorems.hex_2a.hex_53.Thm_CompanionTheory_RgExh_Dec_L_AB_absolute_l2_of_line_chain
import Theorems.hex_64.hex_91.Thm_GlobalTheory_CompanionTheory_LineChainProof_lineChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.AbsoluteL2Bound := absolute_l2_of_line_chain GlobalTheory.CompanionTheory.LineChainProof.lineChain
end CompanionTheory.RgExh.Dec.L.AB
