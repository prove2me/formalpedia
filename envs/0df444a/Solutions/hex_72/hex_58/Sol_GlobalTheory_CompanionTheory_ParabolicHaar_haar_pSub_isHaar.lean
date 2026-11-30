-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParabolicHaar.haar_pSub_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:38.030763+00:00
-- url     : https://prove2.me/submissions/8fe25119-470f-4e2c-9f48-d08bbdbadb28

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence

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
theorem _root_.solution (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) :
    (Measure.haar : Measure (PSub ε A)).IsHaarMeasure := by
  infer_instance
end GlobalTheory.CompanionTheory.ParabolicHaar
