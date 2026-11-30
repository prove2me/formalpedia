-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:55.679656+00:00
-- url     : https://prove2.me/submissions/fe2e12a8-9b2b-4f40-8e6f-bea94479378a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk
namespace UpperTheory.Esk.UnipotentTruncatedIntegral
theorem _root_.solution (Py Q h1 h2 T : ℝ) (hPy : 0 < Py) (hQ : 0 < Q) (hh1 : 0 < h1) (hT : 0 < T) :
    (Py * h1 ≤ T ∧ (Py * Q)⁻¹ * h2 ≤ T) ↔ (h2 / T / Q ≤ Py ∧ Py ≤ T / h1) := by
  rw [inv_mul_le_iff₀ (mul_pos hPy hQ), div_div, div_le_iff₀ (mul_pos hT hQ), le_div_iff₀ hh1]
  have e : Py * Q * T = Py * (T * Q) := by ring
  constructor
  · rintro ⟨a, b⟩; exact ⟨by linarith, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, by linarith⟩
end UpperTheory.Esk.UnipotentTruncatedIntegral
