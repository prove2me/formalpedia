-- Prove2me | solution 1 for Formalism.L2.Th1.B.pderiv_at_variable_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:19:53.592229+00:00
-- url     : https://prove2.me/submissions/3a114128-3cf8-487a-aa9b-85218735db7c

import Mathlib
import Definitions.hex_ef.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementA
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_6e.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_EvalSecondZeroAtVariableZero
import Theorems.hex_ce.hex_f8.Thm_Formalism_G_LogCR_pderiv_psubst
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
theorem _root_.solution {i j : Fin 2} (hij : j ≠ i) (f : PowerSeries K) : pd i (at1 j f) = 0 := by
  unfold at1
  unfold pd
  rw [Formalism.G.LogCR.pderiv_psubst (by simp), MvPowerSeries.pderiv_X, Pi.single_eq_of_ne hij, mul_zero]
end Formalism.L2.Th1.B
