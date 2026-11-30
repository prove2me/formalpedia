-- Prove2me | solution 1 for N4Code.flipCol_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:26.638825+00:00
-- url     : https://prove2.me/submissions/4436e8ab-c002-4169-9661-1125035cabf9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4c.hex_8a.Thm_N4Code_flipCol_involutive


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution : Function.Injective flipCol := by
  intro c c' h
  have h' := congrArg flipCol h
  simpa [flipCol_involutive] using h'
end N4Code
