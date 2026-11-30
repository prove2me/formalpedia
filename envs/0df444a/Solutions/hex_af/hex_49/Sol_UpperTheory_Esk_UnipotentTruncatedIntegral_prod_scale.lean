-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.prod_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:20:33.375401+00:00
-- url     : https://prove2.me/submissions/07f1d5fd-42fc-4c0b-ab42-4a8bee6a9f19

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
theorem _root_.solution {I : Type} [Fintype I] [Nonempty I] (y : I → ℝ) (t : ℝ) (ht : 0 < t) :
    (∏ v, |t * y v|) ^ ((Fintype.card I : ℝ)⁻¹) = t * (∏ v, |y v|) ^ ((Fintype.card I : ℝ)⁻¹) := by
  have : ∏ v, |t * y v| = t ^ Fintype.card I * ∏ v, |y v| := by
    simp only [abs_mul, Finset.prod_mul_distrib, Finset.prod_const, abs_of_pos ht, Finset.card_univ]
  rw [this, Real.mul_rpow (by positivity) (Finset.prod_nonneg fun v _ => abs_nonneg _),
    Real.pow_rpow_inv_natCast ht.le Fintype.card_ne_zero]
end UpperTheory.Esk.UnipotentTruncatedIntegral
