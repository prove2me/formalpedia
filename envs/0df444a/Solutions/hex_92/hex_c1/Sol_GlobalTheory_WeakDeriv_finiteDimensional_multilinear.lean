-- Prove2me | solution 1 for GlobalTheory.WeakDeriv.finiteDimensional_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:50.166951+00:00
-- url     : https://prove2.me/submissions/afa02094-5575-48a6-b531-c2b59e524bcf

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.WeakDeriv
namespace GlobalTheory.WeakDeriv
theorem _root_.solution {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (n : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ) := by
  haveI : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ) :=
    Module.Finite.of_injective
      ((ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => D) ℂ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
end GlobalTheory.WeakDeriv
