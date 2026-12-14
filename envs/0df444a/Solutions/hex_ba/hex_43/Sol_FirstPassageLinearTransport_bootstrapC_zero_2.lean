-- Prove2me | solution 2 for FirstPassageLinearTransport.bootstrapC_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:16.613204+00:00
-- url     : https://prove2.me/submissions/32e23616-e303-4ffe-82df-b06c4afbb076

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
set_option maxHeartbeats 120000
theorem solution {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) :
    bootstrapC p chi Dc 0 = quadraticWindowGlobalConstant eta := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
