-- Prove2me | solution 1 for PI.WeylForKWork.rhoC_ePl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:01:34.18323+00:00
-- url     : https://prove2.me/submissions/4ee8d1cb-b06f-46f8-9041-aaa0141b0a52

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_fb.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Formula
import Theorems.hex_48.hex_08.Thm_PI_WeylForKWork_prod_split
import Theorems.hex_14.hex_9b.Thm_PI_WeylForKWork_card_gt_ePl
import Theorems.hex_6c.hex_ee.Thm_PI_WeylForKWork_card_lt_ePl
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix Finset
variable {N : ℕ}
namespace PI.WeylForKWork
theorem _root_.solution (ε : Fin N → Bool) (i : Fin (nPl ε)) :
    rhoC ε (ePl ε i) = ((nPl ε : ℝ) - 1 - 2 * (i : ℕ)) / 2 := by
  simp only [rhoC]
  rw [card_gt_ePl, card_lt_ePl]
  have hi := i.isLt
  have h1 : (i : ℕ) ≤ nPl ε - 1 := by omega
  have h2 : 1 ≤ nPl ε := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  ring
end PI.WeylForKWork
