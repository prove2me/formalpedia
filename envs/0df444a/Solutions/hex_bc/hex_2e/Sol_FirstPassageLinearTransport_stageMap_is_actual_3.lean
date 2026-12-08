-- Prove2me | solution 3 for FirstPassageLinearTransport.stageMap_is_actual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:01.639814+00:00
-- url     : https://prove2.me/submissions/ac00813a-6575-4921-9f5f-0dadeddc08c0

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
theorem solution {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageMap p n = orbit (stageLength p n) n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stageMap; try unfold orbit; try unfold stageLength; first | rfl | omega | ring | norm_num | simp_all | grind)
