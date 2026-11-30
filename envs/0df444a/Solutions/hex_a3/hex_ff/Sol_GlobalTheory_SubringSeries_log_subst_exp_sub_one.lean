-- Prove2me | solution 1 for GlobalTheory.SubringSeries.log_subst_exp_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:10.457611+00:00
-- url     : https://prove2.me/submissions/b85e1d80-79ac-42de-a3ca-7794ca5909c6

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_98.hex_b9.Thm_GlobalTheory_SubringSeries_cc_exp_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution [CharZero K] :
    (PowerSeries.log K).subst (PowerSeries.exp K - 1) = (PowerSeries.X : PowerSeries K) := by
  have hs : PowerSeries.HasSubst (PowerSeries.exp K - 1) := PowerSeries.HasSubst.exp_sub_one
  have e : (1 + PowerSeries.X) * PowerSeries.derivative K (PowerSeries.log K) = 1 := by
    rw [PowerSeries.deriv_log]
    ext n
    cases n with
    | zero => simp [add_mul]
    | succ n => simp [add_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, pow_succ]
  have e2 := congrArg (PowerSeries.substAlgHom (R := K) hs) e
  rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, add_sub_cancel] at e2
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [PowerSeries.derivative_subst hs, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one,
      PowerSeries.derivative_X, sub_zero, mul_comm]
    exact e2
  · rw [PowerSeries.constantCoeff_X]
    exact PowerSeries.constantCoeff_subst_eq_zero cc_exp_sub_one _ PowerSeries.constantCoeff_log
end GlobalTheory.SubringSeries
