-- Prove2me | solution 2 for GlobalTheory.T.twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:15.21842+00:00
-- url     : https://prove2.me/submissions/874c97f4-db0f-47f5-a79f-19b3d7e5ebd8

import Mathlib
import Definitions.hex_d9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPair
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_09.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPairStatement
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_PerRedTw_reduction_perDecTw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cf : Formalism.L2.Host.CharFrame D) (nch : NChoice D) (tp : Formalism.L2.Host.TupTied D cf nch) (C : ColsTiedSym D) (Tw : TwForms D) (t : SymmetricTwistedColumnsAtPrimes tp C Tw) (Y : DivX D) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0), GlobalTheory.PerQ.PerDecTwT Y t u μ hμ → Formalism.MainNotions.RT.PeriodPointConditions.PerDecTw D Y Tw u μ := by
  first | exact @GlobalTheory.PerRedTw.reduction_perDecTw | exact GlobalTheory.PerRedTw.reduction_perDecTw | (intros; apply GlobalTheory.PerRedTw.reduction_perDecTw <;> assumption)
end _root_.GlobalTheory.T
