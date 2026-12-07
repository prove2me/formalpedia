-- Prove2me | solution 2 for Formalism.IncomingBounds.FlowLoadBounds.continuous_load
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:50.087555+00:00
-- url     : https://prove2.me/submissions/80b0ea1d-83e1-42a3-b2af-76fd431735e4

import Mathlib
import Definitions.hex_e4.hex_2c.Def_Formalism_IncomingBounds_IncomingBound
import Definitions.hex_60.hex_14.Def_Formalism_IncomingBounds_FlowDegreeBounds_MaxFlowValueAttained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
open scoped Pointwise
open Formalism Formalism.IncomingBounds
open Formalism.IncomingBounds.FlowLoadBounds
variable {l d : ℕ} [NeZero d]
theorem solution (s : ZMod d) : Continuous fun x : ZMod d → ℕ → ℝ => dpLoad l d x s := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
