-- Prove2me | solution 1 for GlobalTheory.T.iterated_derivative_homogeneous_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:29.228365+00:00
-- url     : https://prove2.me/submissions/8998b669-c7a1-4f01-80e5-18d06a71f4ce

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Theorems.hex_0c.hex_84.Thm_GlobalTheory_abs_eval_iterate_pderiv_homogeneous_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N k n : ℕ) (rr : MvPolynomial (Fin N) ℝ) (i : Fin N) (U : ℝ) (v : Fin N → ℝ), rr.IsHomogeneous k → n ≤ k → 0 ≤ U → (∀ a, |v a| ≤ U) → |eval v ((pderiv i)^[n] rr)| ≤ (∑ m ∈ rr.support, |rr.coeff m|) * (k : ℝ) ^ n * U ^ (k - n) := by
  first | exact @GlobalTheory.abs_eval_iterate_pderiv_homogeneous_le | exact GlobalTheory.abs_eval_iterate_pderiv_homogeneous_le | (intros; apply GlobalTheory.abs_eval_iterate_pderiv_homogeneous_le <;> assumption)
end _root_.GlobalTheory.T
