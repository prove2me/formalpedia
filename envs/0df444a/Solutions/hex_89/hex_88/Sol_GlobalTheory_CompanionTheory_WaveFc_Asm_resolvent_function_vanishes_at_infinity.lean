-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.resolvent_function_vanishes_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:59.10402+00:00
-- url     : https://prove2.me/submissions/73ffc7e6-4192-4a6a-a7c9-33b596238c14

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution : Continuous rf ∧ Tendsto rf (cocompact ℝ) (𝓝 0) := by
  have hpos : ∀ y : ℝ, 1 + y ^ 2 ≠ 0 := fun y => by positivity
  refine ⟨?_, ?_⟩
  · unfold rf
    exact Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) hpos)
  · have h1 : Tendsto (fun y : ℝ => ‖y‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun y : ℝ => 1 + y ^ 2) (cocompact ℝ) atTop := by
      have h3 : Tendsto (fun y : ℝ => ‖y‖ ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop (by norm_num)).comp h1
      refine tendsto_atTop_mono (fun y => ?_) h3
      rw [Real.norm_eq_abs, sq_abs]
      linarith
    have h4 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp h2)
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm]
    exact h4
end GlobalTheory.CompanionTheory.WaveFc.Asm
