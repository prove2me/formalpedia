-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.theta0Mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:39.746128+00:00
-- url     : https://prove2.me/submissions/19d11ebd-9aaf-4c1a-9f2b-42cda0b33fe8

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_d5.hex_ee.Thm_GlobalTheory_Theta0MeanCompare_posMean_iff
import Theorems.hex_c0.hex_99.Thm_GlobalTheory_Theta0MeanCompare_core_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Theta0MeanCompare
theorem _root_.solution : SignedLogMeans.Theta0Mean ↔ AbsoluteLogMeanBounds.ThetaNullMean ∧ ExplicitPosMean := by
  unfold SignedLogMeans.Theta0Mean SignedLogMeans.Theta0PosMean
  rw [← core_iff, ← posMean_iff]
  tauto
end GlobalTheory.Theta0MeanCompare
