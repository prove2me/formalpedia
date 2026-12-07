-- Prove2me | solution 1 for GlobalTheory.T.weyl_lemma_mollified_harmonic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:37:41.217244+00:00
-- url     : https://prove2.me/submissions/915410cf-093f-43bf-85d9-d522d7aecef0

import Mathlib
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
import Theorems.hex_d4.hex_fe.Thm_GlobalTheory_WeakHarmonicConv_harmonicOnNhd_convolution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (u : ℂ → ℝ), Continuous u → (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ w : ℂ, u w * Laplacian.laplacian φ w = 0) → ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → InnerProductSpace.HarmonicOnNhd (MeasureTheory.convolution ψ u (ContinuousLinearMap.lsmul ℝ ℝ) volume) univ := by
  first | exact @GlobalTheory.WeakHarmonicConv.harmonicOnNhd_convolution | exact GlobalTheory.WeakHarmonicConv.harmonicOnNhd_convolution | (intros; apply GlobalTheory.WeakHarmonicConv.harmonicOnNhd_convolution <;> assumption)
end _root_.GlobalTheory.T
