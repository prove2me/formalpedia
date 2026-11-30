-- Prove2me | solution 1 for PI.WGL.EqvWt.weight_lastW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:07:28.435102+00:00
-- url     : https://prove2.me/submissions/37d56d68-84b3-42f1-80e8-6be34557b8b3

import Definitions.hex_17.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDefs
import Definitions.hex_70.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftEqvWt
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
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
open PI.WGL.EqvWt
namespace PI.WGL.EqvWt
theorem _root_.solution {n : ℕ} (m : Fin (n + 1) × Fin (n + 1) →₀ ℕ) :
    Finsupp.weight (lastW (n + 1)) m = rowDeg m (Fin.last n) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  unfold rowDeg
  rw [Finset.sum_eq_single (Fin.last n)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp [lastW]
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    have hb' : ¬ (b.1 = n) := fun h => hb (Fin.ext (by simp [h]))
    simp [lastW, hb']
  · simp
end PI.WGL.EqvWt
