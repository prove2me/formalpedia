-- Prove2me | solution 2 for Formalism.IncomingBounds.FlowLoadBounds.continuous_flowVal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:42.561699+00:00
-- url     : https://prove2.me/submissions/6e84dae9-b53d-4804-963a-6128ae6c4324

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
theorem solution : Continuous fun x : ZMod d → ℕ → ℝ => flowVal d x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ZMod; try unfold flowVal; first | fun_prop | continuity | measurability | simp_all | aesop)
