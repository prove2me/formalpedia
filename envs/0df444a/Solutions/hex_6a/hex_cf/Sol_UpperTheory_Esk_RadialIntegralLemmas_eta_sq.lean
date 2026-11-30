-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.eta_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:41:05.40894+00:00
-- url     : https://prove2.me/submissions/e54f5a3b-d3bb-4f4e-b1be-c17408c79bfb

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (a b : ℝ) (hb : b ≠ 0) : ‖eta a b ^ 2‖ = 1 ∧ eta a b ^ 2 ≠ 1 := by
  have hp : 0 < a ^ 2 + b ^ 2 := by positivity
  have hs : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  constructor
  · rw [norm_pow, Complex.sq_norm, eta, Complex.normSq_div, Complex.normSq_ofReal,
      Real.mul_self_sqrt hp.le, Complex.normSq_apply]
    simp
    field_simp
  · intro h
    have h' : ((a : ℂ) - b * Complex.I) ^ 2 = ((Real.sqrt (a ^ 2 + b ^ 2) ^ 2 : ℝ) : ℂ) := by
      rw [eta, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hs)] at h
      rw [h]; push_cast; ring
    rw [Real.sq_sqrt hp.le] at h'
    have h2 := congrArg Complex.re h'
    simp [sq] at h2
    apply hb
    nlinarith
end UpperTheory.Esk.RadialIntegralLemmas
