-- Prove2me | solution 2 for CohnElkies.stripSchwarzExponential_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:18.681758+00:00
-- url     : https://prove2.me/submissions/0ae41c72-6a4b-4cf6-9ff3-d7fea16582d5

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology
theorem solution (ℓ : ℝ) (z : ℂ) :
    Continuous (fun y : ℝ => stripSchwarzExponential ℓ z y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold stripSchwarzExponential; first | fun_prop | continuity | measurability | simp_all | aesop)
