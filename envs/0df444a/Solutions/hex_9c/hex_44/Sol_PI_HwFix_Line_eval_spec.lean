-- Prove2me | solution 1 for PI.HwFix.Line.eval_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:07:00.097881+00:00
-- url     : https://prove2.me/submissions/b6816721-96cc-475b-ae25-b6f8066efc4b

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution (τ : ι) (y : ι × Fin n × Fin n → ℂ) (z : Fin n × Fin n → ℂ) (P : Pol ℂ ι n) :
    eval z (spec τ y P) = eval (fun v => if v.1 = τ then z v.2 else y v) P := by
  have h : (aeval z).comp (spec τ y) =
      aeval (fun v : ι × Fin n × Fin n => if v.1 = τ then z v.2 else y v) := by
    apply MvPolynomial.algHom_ext
    intro v
    by_cases hv : v.1 = τ <;> simp [spec, hv]
  have := congrArg (fun φ => φ P) h
  simpa [MvPolynomial.coe_aeval_eq_eval] using this
end PI.HwFix.Line
