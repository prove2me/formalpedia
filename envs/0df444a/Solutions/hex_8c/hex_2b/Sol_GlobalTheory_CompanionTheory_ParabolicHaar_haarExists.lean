-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParabolicHaar.haarExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:01:56.256155+00:00
-- url     : https://prove2.me/submissions/7c9aa8cd-52df-479c-8926-4bc531818c07

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Theorems.hex_72.hex_58.Thm_GlobalTheory_CompanionTheory_ParabolicHaar_haar_pSub_isHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParabolicHaar
open CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ParabolicHaar
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.HaarExists := by
  intro n ε A _
  exact ⟨Measure.haar, haar_pSub_isHaar ε A⟩
end GlobalTheory.CompanionTheory.ParabolicHaar
