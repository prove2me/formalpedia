-- Prove2me | solution 2 for SoberonConvexBody.Walsh4.charZ_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:32.951641+00:00
-- url     : https://prove2.me/submissions/650ebf9b-198f-43a3-87b0-4620a6db4834

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution (s : Pattern) : charZ ∅ s = 1 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
