-- Prove2me | solution 2 for FirstPassageLinearTransport.stageClock_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:15.661298+00:00
-- url     : https://prove2.me/submissions/37c626e7-4fff-451b-9e30-8ad2e8049064

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
set_option maxHeartbeats 120000
theorem solution {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageClock p 0 n = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
