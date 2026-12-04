-- Prove2me | solution 1 for GlobalTheory.T.FubiniParabolicMultiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:24:35.100686+00:00
-- url     : https://prove2.me/submissions/79b4dcd2-9126-4617-89bb-e27356a4cf4f

import Mathlib
import Definitions.hex_33.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FubiniParabolicMultiple
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_7b.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FubiniParabolicMultipleStatement
import Theorems.hex_91.hex_14.Thm_GlobalTheory_CompanionTheory_FubNM_fub2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.S.Fub2 := by
  first | exact @GlobalTheory.CompanionTheory.FubNM.fub2 | exact GlobalTheory.CompanionTheory.FubNM.fub2 | (intros; apply GlobalTheory.CompanionTheory.FubNM.fub2 <;> assumption)
end _root_.GlobalTheory.T
