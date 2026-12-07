-- Prove2me | solution 2 for FirstPassageLinearTransport.stageMap_is_actual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:56.096962+00:00
-- url     : https://prove2.me/submissions/59bb6d92-ad9c-4d48-a8ed-500034905896

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
theorem solution {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageMap p n = orbit (stageLength p n) n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
