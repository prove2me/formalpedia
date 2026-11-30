-- Prove2me | solution 1 for cutB_eventually_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:02.147131+00:00
-- url     : https://prove2.me/submissions/096f9f23-97bc-4bd9-ba17-ab2f2e867aa4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_0b.hex_5f.Thm_cutB_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    cutB t =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : Continuous fun y : ℂ => 1 - ‖y‖ ^ 2 := continuous_const.sub (continuous_norm.pow 2)
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
    (show 1 - ‖z‖ ^ 2 < t by nlinarith)] with y hy
  exact cutB_eq_zero ht (le_of_lt hy)
