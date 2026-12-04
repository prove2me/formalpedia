-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_phF_sub_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:02.653095+00:00
-- url     : https://prove2.me/submissions/1bfda2da-5974-4dc7-ae88-f20ba6fc3a2b

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Theorems.hex_05.hex_a6.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_phF_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution {y y' M : ℝ} (hy' : 1 ≤ y') (h : y' ≤ y) (hyM : y ≤ M) :
    |phF y - phF y'| ≤ (y - y') * Real.log M := by
  have hy : 0 < y := by linarith
  have hy'0 : 0 < y' := by linarith
  have hlow : phF y' - phF y ≤ (y' - y) * Real.log y' := phF_sub_le hy'0 hy
  have hneg : (y' - y) * Real.log y' ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hy')
  have hup : phF y - phF y' ≤ (y - y') * Real.log y := phF_sub_le hy hy'0
  have hlog : Real.log y ≤ Real.log M := Real.log_le_log hy hyM
  have hup' : (y - y') * Real.log y ≤ (y - y') * Real.log M :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
