-- Prove2me | solution 2 for continuous_coefOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:50.717378+00:00
-- url     : https://prove2.me/submissions/0d049d28-36da-4247-975c-055a3ad856bc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : Continuous (coefOf k) := by
  unfold coefOf
  fun_prop
