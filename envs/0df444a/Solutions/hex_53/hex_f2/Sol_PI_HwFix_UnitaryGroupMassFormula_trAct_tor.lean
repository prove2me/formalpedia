-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.trAct_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:19.163355+00:00
-- url     : https://prove2.me/submissions/0db5d05d-a2a5-4e75-9d4b-2a1ced16b521

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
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
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {ι : Type} [Fintype ι] (n : ℕ) (s : ℂˣ) :
    trAct (fun _ : ι => tor n s) = sc (wt ι n) (s : ℂ) := by
  apply MvPolynomial.algHom_ext
  intro v
  obtain ⟨τ, a, c⟩ := v
  simp only [Formalism.L2.DIV.trAct, Formalism.GradedWeylDivisibility.blockAct, sc, MvPolynomial.aeval_X, wt, tor]
  rw [Finset.sum_eq_single a]
  · simp [Matrix.transpose_apply]
  · intro b _ hb
    simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hb]
  · simp
end PI.HwFix.UnitaryGroupMassFormula
