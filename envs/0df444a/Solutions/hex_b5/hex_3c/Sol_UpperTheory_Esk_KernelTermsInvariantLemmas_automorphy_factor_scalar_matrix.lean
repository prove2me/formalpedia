-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.automorphy_factor_scalar_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:51.474625+00:00
-- url     : https://prove2.me/submissions/3fc3e9dc-e35d-4d47-955e-fa4d244505ef

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof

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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (k : ℕ) (g : GL (Fin 2) ℝ) (hb : g 0 1 = 0) (hc : g 1 0 = 0) (h : g 0 0 = g 1 1) (z : P) :
    j1 k g z = ((SignType.sign (g 0 0) : ℝ) : ℂ) ^ k := by
  have ha : g 0 0 ≠ 0 := by
    intro h0
    apply g.det_ne_zero
    simp [det_eq, hb, hc, h0, ← h]
  have hden : den g z.1 = ((g 0 0 : ℝ) : ℂ) := by
    simp [den, hc, h]
  have hr : |g.val.det| ^ (-(k : ℝ) / 2) = (|g 0 0| ^ k)⁻¹ := by
    have e : |g.val.det| = |g 0 0| ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, det_eq, hb, hc, ← h]
      simp [sq, abs_mul]
    rw [e, ← Real.rpow_mul (abs_nonneg _)]
    have e2 : ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -((k : ℕ) : ℝ) := by push_cast; ring
    rw [e2, Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
  have key : g 0 0 ^ k * (|g 0 0| ^ k)⁻¹ = (SignType.sign (g 0 0) : ℝ) ^ k := by
    have hs : g 0 0 ^ k = (SignType.sign (g 0 0) : ℝ) ^ k * |g 0 0| ^ k := by
      rw [← mul_pow, sign_mul_abs]
    rw [hs, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.2 ha)), mul_one]
  calc j1 k g z = ((g 0 0 ^ k * (|g 0 0| ^ k)⁻¹ : ℝ) : ℂ) := by
        unfold j1
        rw [hr, hden, Complex.ofReal_mul, Complex.ofReal_pow]
    _ = ((SignType.sign (g 0 0) : ℝ) : ℂ) ^ k := by rw [key, Complex.ofReal_pow]
end UpperTheory.Esk.KernelTermsInvariantLemmas
