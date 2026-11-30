-- Prove2me | solution 1 for GlobalTheory.T.heckeThetaKernel_poisson_summation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:07:19.462455+00:00
-- url     : https://prove2.me/submissions/08108b79-ff59-4bdc-bf91-157395cadc59

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeThetaKernelPoissonSummation
import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormWt
import Definitions.hex_48.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussZero
import Definitions.hex_8f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeThetaKernelPoissonSummationStatement
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_HeckePoisson_theta_poisson


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (I : Type) [Fintype I] (φ : I → K →+* ℂ), GlobalTheory.CMVal.IsCMType φ → ∀ (n : I → ℤ) (M : Ideal (NumberField.RingOfIntegers K)) (F : NumberField.RingOfIntegers K → ℂ), M ≠ ⊥ → (∀ α μ : NumberField.RingOfIntegers K, μ ∈ M → F (α + μ) = F α) → ∃ (a : (I → ℂ) → ℂ) (κ : ℂ), (∀ ε : ℝ, 0 < ε → Summable (fun v => ‖a v‖ * Real.exp (-ε * ‖v‖ ^ 2))) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ v, a v ≠ 0 → v ≠ 0 → δ ≤ ‖v‖) ∧ ∀ y : I → ℝ, GlobalTheory.HeckeTheta.theta (fun α : NumberField.RingOfIntegers K => GlobalTheory.HeckeTheta.emb φ (α : K)) F n y = κ * (Real.exp (-∑ i, y i) : ℂ) * GlobalTheory.HeckeTheta.theta (fun v : I → ℂ => v) a n (-y) := by
  first | exact @GlobalTheory.HeckePoisson.theta_poisson | exact GlobalTheory.HeckePoisson.theta_poisson | (intros; apply GlobalTheory.HeckePoisson.theta_poisson <;> assumption)
end _root_.GlobalTheory.T
