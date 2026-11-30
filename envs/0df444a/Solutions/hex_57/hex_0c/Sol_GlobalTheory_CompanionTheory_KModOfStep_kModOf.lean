-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KModOfStep.kModOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:42:20.344709+00:00
-- url     : https://prove2.me/submissions/4c45bc79-0a22-4e63-81e6-ba506f01f2fb

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_c9.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KModOf
import Theorems.hex_09.hex_30.Thm_CompanionTheory_D_LK_hKModExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KModOfStep
namespace GlobalTheory.CompanionTheory.KModOfStep
theorem _root_.solution : CompanionTheory.RgExh.Fin.KModOf := by
  intro n ε H _ _ _ σ hU hI
  exact CompanionTheory.D.LK.hKModExists n ε H σ hU hI
end GlobalTheory.CompanionTheory.KModOfStep
