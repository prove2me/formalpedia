-- Prove2me | solution 1 for GlobalTheory.FlagHook.detE_eq_C_mul_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:00.45852+00:00
-- url     : https://prove2.me/submissions/f5d8af13-bb0a-4472-8daa-f3f95289abc3

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatioStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) :
    detE n = C (∏ c, ((n c).factorial : ℝ))⁻¹ *
      Matrix.det (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ n c) := by
  unfold detE
  have h := Matrix.det_mul_row (fun c : Fin N => (C (((n c).factorial : ℝ)⁻¹) : MvPolynomial (Fin N) ℝ))
    (Matrix.of fun i c : Fin N => (X i : MvPolynomial (Fin N) ℝ) ^ n c)
  rw [← Finset.prod_inv_distrib, map_prod, ← h]
  rfl
end GlobalTheory.FlagHook
