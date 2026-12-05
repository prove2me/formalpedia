-- Prove2me | solution 1 for GlobalTheory.T.action_linear_logCoordinates_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:19:48.149103+00:00
-- url     : https://prove2.me/submissions/bcc4c3cb-0671-4fab-bea3-c8703dfdc4fa

import Mathlib
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegral
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_16.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegralStatement
import Theorems.hex_49.hex_8d.Thm_GlobalTheory_IsoTriv_actSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
theorem solution : ActSt := by
  first | exact @GlobalTheory.IsoTriv.actSt | exact GlobalTheory.IsoTriv.actSt | (intros; apply GlobalTheory.IsoTriv.actSt <;> assumption)
