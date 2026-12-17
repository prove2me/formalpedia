-- Prove2me | solution 1 for GlobalTheory.T.complete_symmetric_mul_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:14.953243+00:00
-- url     : https://prove2.me/submissions/5f4ca0b8-a970-4759-9ddd-1fcfbf26e1c3

import Mathlib
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Theorems.hex_13.hex_a4.Thm_GlobalTheory_LineForm_aeval_hs_mul_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k : ℕ, aeval ![X 0 + X 1, X 0 * X 1] (hs k) * (X 0 - X 1) = (X 0 ^ (k + 1) - X 1 ^ (k + 1) : MvPolynomial (Fin 2) ℝ) := by
  first | exact @GlobalTheory.LineForm.aeval_hs_mul_sub | exact GlobalTheory.LineForm.aeval_hs_mul_sub | (intros; apply GlobalTheory.LineForm.aeval_hs_mul_sub <;> assumption)
end _root_.GlobalTheory.T
