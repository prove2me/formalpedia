-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:02.318279+00:00
-- url     : https://prove2.me/submissions/2683cfd0-6fa7-4da7-8f7a-759d65bc6139

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_72.hex_71.Thm_GlobalTheory_CompanionTheory_HtKernel_continuous_twK
import Theorems.hex_c1.hex_78.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_normOne_height_le
import Theorems.hex_6c.hex_1e.Thm_GlobalTheory_CompanionTheory_HtKernel_twKQ_mk
import Theorems.hex_47.hex_7e.Thm_GlobalTheory_CompanionTheory_HtKernel_exists_forall_norm_twK_le
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution : G2 → HtC := by
  intro G2h
  refine ⟨fun E _ _ n Y => isCompact_normOne_height_le E n Y, ?_⟩
  intro F E _ _ _ _ _ _ σ hσ n hn μ _ θ hθ f hf
  have := Reduction.isFiniteMeasure_quotientMeasure (K := E) (n := n) μ
  obtain ⟨B, hB⟩ := exists_forall_norm_twK_le G2h F E σ hσ n hn μ θ hθ f hf
  have hm : Measurable (twKQ θ f) := by
    refine measurable_from_quotient.2 ?_
    have : (twKQ θ f) ∘ Quotient.mk'' = twK θ f := funext fun x => twKQ_mk E n μ θ f x
    rw [this]
    exact (continuous_twK E n μ θ f).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => ?_)
  exact hB _
end GlobalTheory.CompanionTheory.HtKernel
