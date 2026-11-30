-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.signedMean_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:24:09.754184+00:00
-- url     : https://prove2.me/submissions/6e3066b2-4308-41cc-a9fc-a8c952b453cb

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_Theta0MeanCompare_meanLog_eq
import Theorems.hex_18.hex_3b.Thm_GlobalTheory_Theta0MeanCompare_kronBound_le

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
theorem _root_.solution :
    ((∀ D : D7, SignedLogMeans.SignedMean D) ∧ ∀ D : D7, SignedLogMeans.MeanLeL D) ↔ AbsoluteLogMeanBounds.SignedMean := by
  constructor
  · rintro ⟨h1, h2⟩ D cc δ M _ t hS
    rw [← meanLog_eq]
    exact ⟨h1 D cc δ M t hS, fun L hL => ⟨kronBound_le D hL, h2 D cc δ M t hS L hL⟩⟩
  · intro h
    refine ⟨fun D cc δ M _ t hS => ?_, fun D cc δ M _ t hS L hL => ?_⟩
    · rw [meanLog_eq]; exact (h D cc δ M t hS).1
    · rw [meanLog_eq]; exact ((h D cc δ M t hS).2 L hL).2
end GlobalTheory.Theta0MeanCompare
