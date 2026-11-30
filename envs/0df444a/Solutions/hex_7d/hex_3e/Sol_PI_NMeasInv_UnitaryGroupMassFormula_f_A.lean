-- Prove2me | solution 1 for PI.NMeasInv.UnitaryGroupMassFormula.f_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T07:28:40.497986+00:00
-- url     : https://prove2.me/submissions/fdf7d6e4-c8f2-40bb-88ce-f76b73c52f46

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_2c.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_AmatInvMul
import Theorems.hex_07.hex_ae.Thm_PI_NMeasInv_UnitaryGroupMassFormula_f_sum_e
import Theorems.hex_55.hex_e2.Thm_PI_NMeasInv_UnitaryGroupMassFormula_f_sum_f
import Theorems.hex_ac.hex_8f.Thm_PI_NMeasInv_UnitaryGroupMassFormula_f_Pw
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
open Matrix
open PI PI.NMeasInv PI.NMeasInv.UnitaryGroupMassFormula
variable {n r : ℕ} (ε : Fin n → Bool)
variable {ε} {e f : Fin r → Fin n → ℂ}
variable (hG : Gram ε e f)
include hG
namespace PI.NMeasInv.UnitaryGroupMassFormula
theorem _root_.solution (s : Fin r → ℝ) (b : Fin r) (v : Fin n → ℂ) :
    hJ ε (f b) (Afun ε e f s v) = (s b : ℂ) * hJ ε (f b) v := by
  unfold Afun
  simp only [hJ_add, f_sum_e hG, f_sum_f hG, f_Pw hG, add_zero]
end PI.NMeasInv.UnitaryGroupMassFormula
