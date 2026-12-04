-- Prove2me | solution 1 for unitarity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:06:40.498548+00:00
-- url     : https://prove2.me/submissions/400ab6e3-cc87-4527-bf7e-7cf521e383ba

import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
import Definitions.hex_01.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFactsStatement
import Definitions.hex_c2.hex_67.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnits_Unitarity
import Theorems.hex_a1.hex_37.Thm_CompanionTheory_RgExh_Hk_UnitB_unit_of_dualFacts
import Theorems.hex_f9.hex_4d.Thm_GlobalTheory_T_HeckeDualityFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
theorem _root_.solution : CompanionTheory.RgExh.Hk.Unit := CompanionTheory.RgExh.Hk.UnitB.unit_of_dualFacts GlobalTheory.T.HeckeDualityFacts
