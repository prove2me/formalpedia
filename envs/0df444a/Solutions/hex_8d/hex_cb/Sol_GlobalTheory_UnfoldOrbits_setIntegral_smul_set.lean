-- Prove2me | solution 1 for GlobalTheory.UnfoldOrbits.setIntegral_smul_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:11.483354+00:00
-- url     : https://prove2.me/submissions/66214912-241b-4bdc-b63d-155c730d552d

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.UnfoldOrbits
theorem _root_.solution (μ : Measure G) [μ.IsMulLeftInvariant] (a : G) (s : Set G) (h : G → ℂ) :
    ∫ x in a • s, h x ∂μ = ∫ x in s, h (a * x) ∂μ := by
  rw [← Set.image_smul]
  exact (measurePreserving_mul_left μ a).setIntegral_image_emb
    (MeasurableEquiv.mulLeft a).measurableEmbedding h s
end GlobalTheory.UnfoldOrbits
