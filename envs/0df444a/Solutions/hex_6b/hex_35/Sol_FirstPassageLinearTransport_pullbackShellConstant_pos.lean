-- Prove2me | solution 1 for FirstPassageLinearTransport.pullbackShellConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:40:53.741798+00:00
-- url     : https://prove2.me/submissions/87fbe8b7-088c-49e2-9289-44198e4836f5

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Theorems.hex_d6.hex_58.Thm_FirstPassageLinearTransport_extendedWindow_powerDense
import Theorems.hex_b9.hex_84.Thm_FirstPassageLinearTransport_transportGap_pos
import Theorems.hex_ee.hex_b8.Thm_FirstPassageLinearTransport_PowerDense_C_pos


set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {r eta chi Dc : ℝ}
    (p : StageSetup r eta) (hchi : chi < r) :
    0 < pullbackShellConstant p chi Dc := by
  unfold pullbackShellConstant
  have hq := transportGap_pos hchi
  have hW := extendedWindow_powerDense p
  have hC := hW.C_pos
  positivity
end FirstPassageLinearTransport
