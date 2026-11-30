-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgPath.pathEndNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:43:34.90335+00:00
-- url     : https://prove2.me/submissions/fbb8e60f-c8ce-471b-958f-5ddd2ed88c3e

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_83.hex_05.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PathEndEqAddNat
import Theorems.hex_a7.hex_78.Thm_GlobalTheory_CompanionTheory_RgPath_pathEnd_eq_add_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
open CompanionTheory.RgExh
namespace GlobalTheory.CompanionTheory.RgPath
theorem _root_.solution : CompanionTheory.RgExh.Fin.PathEndNat := fun _ χ ss => pathEnd_eq_add_nat ss χ
end GlobalTheory.CompanionTheory.RgPath
