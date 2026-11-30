-- Prove2me | solution 1 for GlobalTheory.T.sum_two_pow_pred_mul_exp_neg_le_exp_neg_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:46.262207+00:00
-- url     : https://prove2.me/submissions/c2350996-78c9-495a-a712-1ce76cdd21af

import Mathlib
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThird
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThirdStatement
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_sum_two_pow_pred_mul_exp_neg_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (x : ℝ), 15 ≤ x → ∑ J ∈ Finset.Icc 1 q, (2 : ℝ) ^ (J - 1) * Real.exp (-(1 / 2 * J * x)) ≤ Real.exp (-(1 / 3 * x)) := by
  first | exact @GlobalTheory.sum_two_pow_pred_mul_exp_neg_le | exact GlobalTheory.sum_two_pow_pred_mul_exp_neg_le | (intros; apply GlobalTheory.sum_two_pow_pred_mul_exp_neg_le <;> assumption)
end _root_.GlobalTheory.T
