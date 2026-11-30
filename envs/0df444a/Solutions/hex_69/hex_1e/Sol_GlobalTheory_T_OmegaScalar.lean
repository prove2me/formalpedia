-- Prove2me | solution 1 for GlobalTheory.T.OmegaScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:43:40.126401+00:00
-- url     : https://prove2.me/submissions/5d0ca35b-a3d8-4440-a71e-4f6a9f2d270d

import Mathlib
import Definitions.hex_b7.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OmegaScalar
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_78.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OmegaScalarStatement
import Theorems.hex_90.hex_23.Thm_GlobalTheory_CompanionTheory_RgExhHecke_OmScalP_omScal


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
theorem _root_.solution : CompanionTheory.RgExh.Hk.OmScal := by
  first | exact @GlobalTheory.CompanionTheory.RgExhHecke.OmScalP.omScal | exact GlobalTheory.CompanionTheory.RgExhHecke.OmScalP.omScal | (intros; apply GlobalTheory.CompanionTheory.RgExhHecke.OmScalP.omScal <;> assumption)
end _root_.GlobalTheory.T
