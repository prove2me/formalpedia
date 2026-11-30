-- Prove2me | solution 1 for Formalism.L2.Th1.B.eval_second_zero_at_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T10:21:16.628985+00:00
-- url     : https://prove2.me/submissions/c97714b9-0a3c-44e8-97b9-a382192b6935

import Mathlib
import Definitions.hex_ef.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementA
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_6e.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_EvalSecondZeroAtVariableZero
import Theorems.hex_16.hex_57.Thm_Formalism_L2_Th1_B_eval_second_zero_sub
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Th1_B_eval_second_zero_X_zero
import Theorems.hex_a8.hex_b8.Thm_Formalism_L2_Th1_B_eval_second_zero_X_one
import Theorems.hex_61.hex_91.Thm_Formalism_L2_Th1_B_evalYZero_subst
import Theorems.hex_a2.hex_9e.Thm_Formalism_L2_Th1_B_psubst_X
import Theorems.hex_35.hex_1b.Thm_Formalism_InvariantFactorPaths_G7_coeff_single_variable_series


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
open Formalism.InvariantFactorPaths.G7 (at1 coeff_single_variable_series)
open MvPowerSeries (coeff constantCoeff)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B
theorem _root_.solution (f : PowerSeries K) : ev0 (atD f) = f := by
  unfold atD
  rw [evalYZero_subst _ (by simp), eval_second_zero_sub, eval_second_zero_X_zero, eval_second_zero_X_one, sub_zero, psubst_X]
end Formalism.L2.Th1.B
