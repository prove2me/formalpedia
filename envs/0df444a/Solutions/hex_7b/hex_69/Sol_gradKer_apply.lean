-- Prove2me | solution 1 for gradKer_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:14.096633+00:00
-- url     : https://prove2.me/submissions/962dc74d-7905-40a7-955f-c11e86094d03

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (y u : ℂ) : gradKer y u = (‖y‖ ^ 2)⁻¹ * (y.re * u.re + y.im * u.im) := by
  simp [gradKer, Complex.inner, mul_comm]
