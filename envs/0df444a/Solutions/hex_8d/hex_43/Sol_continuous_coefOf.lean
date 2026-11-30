-- Prove2me | solution 1 for continuous_coefOf
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:04:43.168908+00:00
-- url     : https://prove2.me/submissions/8e3849ab-07f2-4ad7-a662-72f23c12384e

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

theorem solution : Continuous (coefOf k) := by
  unfold coefOf
  fun_prop
