-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.shift_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:14.613091+00:00
-- url     : https://prove2.me/submissions/56c3de13-3e39-48cc-88b0-e01356f1572e

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Theorems.hex_b2.hex_fb.Thm_GlobalTheory_FlagHookShift_eval_shiftE
import Theorems.hex_bc.hex_aa.Thm_GlobalTheory_FlagHookShift_eval_zero_shiftE
import Theorems.hex_46.hex_c0.Thm_GlobalTheory_FlagHookShift_derivative_shiftE_rho
import Theorems.hex_20.hex_01.Thm_GlobalTheory_FlagHookShift_derivative_shiftR
import Theorems.hex_b8.hex_00.Thm_GlobalTheory_FlagHookShift_eval_eq_of_derivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution : ∀ (N k : ℕ) (a : ℝ), 2 ≤ k → k ≤ N →
    aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (hookR N k) = hookR N k ∧
    aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (detE (rho N)) = detE (rho N) := by
  intro N k a h2 hk
  constructor
  · have := eval_eq_of_derivative _ (derivative_shiftR h2 hk) (C a)
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, eval_shiftE, eval_zero_shiftE] at this
    simpa [hookR, map_sum] using this
  · rw [← eval_shiftE, eval_eq_of_derivative _ (derivative_shiftE_rho N), eval_zero_shiftE]
end GlobalTheory.FlagHookShift
