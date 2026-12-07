-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUInt.kernel_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:47.380562+00:00
-- url     : https://prove2.me/submissions/2379f716-ee33-46e5-b87b-6ef1ce957823

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodIntegrandMajorant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt
namespace GlobalTheory.CompanionTheory.PerUInt
theorem _root_.solution (k : ℕ) (σ Y c E : ℝ) (hY : 0 < Y) (hc : 0 < c) :
    (Y ^ ((2 * (k : ℝ) - 1) / 2) * E) * (Y * c) ^ (-(3 : ℝ) / 2) *
        ((c / 2) ^ ((1 : ℝ) / 2) / (Y * c)) ^ (σ - 1) =
      2 ^ ((1 - σ) / 2) * (Y ^ ((k : ℝ) - 1 - σ) * E * c ^ (-1 - σ / 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hw : 0 < (c / 2) ^ ((1 : ℝ) / 2) / (Y * c) := by positivity
  have hlog : Real.log ((c / 2) ^ ((1 : ℝ) / 2) / (Y * c)) =
      (Real.log c - Real.log 2) / 2 - (Real.log Y + Real.log c) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_div hc.ne' h2.ne', Real.log_mul hY.ne' hc.ne']
    ring
  rw [Real.rpow_def_of_pos hY, Real.rpow_def_of_pos (mul_pos hY hc), Real.rpow_def_of_pos hw,
    Real.rpow_def_of_pos h2, Real.rpow_def_of_pos hY, Real.rpow_def_of_pos hc, hlog,
    Real.log_mul hY.ne' hc.ne']
  have e : ∀ a b c' : ℝ, Real.exp a * E * Real.exp b * Real.exp c' =
      Real.exp (a + b + c') * E := by
    intro a b c'
    rw [Real.exp_add, Real.exp_add]
    ring
  have e' : ∀ a b c' : ℝ, Real.exp a * (Real.exp b * E * Real.exp c') =
      Real.exp (a + b + c') * E := by
    intro a b c'
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [e, e']
  congr 2
  ring
end GlobalTheory.CompanionTheory.PerUInt
