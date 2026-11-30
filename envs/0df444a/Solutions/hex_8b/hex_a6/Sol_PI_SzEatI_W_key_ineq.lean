-- Prove2me | solution 1 for PI.SzEatI.W.key_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:18:42.485626+00:00
-- url     : https://prove2.me/submissions/748393b2-5257-4778-a220-8137c0eb00d6

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_7b.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_ExpPowEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution (c0 E w : ℝ) (hE : 0 ≤ E) (hw : 1 + |c0| + 18 + 4 * E ≤ w) :
    c0 + 4 * (E * w) + 2 * w ^ 2 + 12 * w ≤ w ^ 6 := by
  have hw1 : 1 ≤ w := by have := abs_nonneg c0; linarith
  have hw2 : w ≤ w ^ 2 := by nlinarith
  have hw21 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hw3 : w ^ 3 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
  have h1 : |c0| ≤ |c0| * w ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hw21
  have h2 : E * w ≤ E * w ^ 2 := mul_le_mul_of_nonneg_left hw2 hE
  have h3 : (|c0| + 18 + 4 * E) * w ^ 2 ≤ w * w ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
  have h4 : w * w ^ 2 = w ^ 3 := by ring
  have h5 := le_abs_self c0
  nlinarith
end PI.SzEatI.W
