-- Prove2me | solution 1 for GlobalTheory.T.mem_of_closedSubmodule_gaussian_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:59.687309+00:00
-- url     : https://prove2.me/submissions/ff684799-d227-4400-bc03-89078fc6363b

import Mathlib
import Definitions.hex_f1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedSubmoduleGaussianConvolution
import Mathlib
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedSubmoduleGaussianConvolutionStatement
import Theorems.hex_65.hex_8b.Thm_GlobalTheory_ConvSeries_mem_of_conv_gaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℂ (SchwartzMap E ℂ)), IsClosed (M : Set (SchwartzMap E ℂ)) →
    (∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M) →
    ∀ (b c : ℝ), 0 < b → 0 < c →
    (∀ g : SchwartzMap E ℂ, (∀ y, g y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ))) → g ∈ M) →
    ∀ (h u : SchwartzMap E ℂ),
      (∀ y, u y = ∫ a, Complex.exp (-((b * ‖a‖ ^ 2 : ℝ) : ℂ)) * h a * Complex.exp (-((c * ‖y - a‖ ^ 2 : ℝ) : ℂ))) →
      u ∈ M := by
  first | exact @GlobalTheory.ConvSeries.mem_of_conv_gaussian | exact GlobalTheory.ConvSeries.mem_of_conv_gaussian | (intros; apply GlobalTheory.ConvSeries.mem_of_conv_gaussian <;> assumption)
