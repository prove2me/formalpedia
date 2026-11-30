-- Prove2me | solution 1 for PI.GGConvScalarW.trace_representation_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:08:07.334839+00:00
-- url     : https://prove2.me/submissions/33686be8-45a0-4922-8512-21625ab3525c

import Mathlib
import Definitions.hex_7f.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_CardUNeZero
import Definitions.hex_6c.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_Reindex
import Theorems.hex_51.hex_11.Thm_PI_GGConvScalarW_representation_conjugate_gamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.GGConvScalarW
open Formalism.L2.SG.GGMirabolic Finset
namespace PI.GGConvScalarW
theorem _root_.solution : TraceRepGam := by
  intro F _ _ k ψ₀ V _ _ _ π
  rw [representation_conjugate_gamma F k ψ₀ V π, map_sum]

  have h : ∀ y : GL (Fin k) F,
      LinearMap.trace ℂ V ((π y⁻¹) ∘ₗ projQ ψ₀ π ∘ₗ π y) = LinearMap.trace ℂ V (projQ ψ₀ π) := by
    intro y
    show LinearMap.trace ℂ V (π y⁻¹ * (projQ ψ₀ π * π y)) = _
    rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end PI.GGConvScalarW
