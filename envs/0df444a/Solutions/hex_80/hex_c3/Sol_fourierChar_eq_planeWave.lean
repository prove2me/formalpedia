-- Prove2me | solution 1 for fourierChar_eq_planeWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:28.939186+00:00
-- url     : https://prove2.me/submissions/7e91ff84-9f3e-4fae-802c-49123c28b699

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_6b.Thm_pwL_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ξ z : ℂ) : ((𝐞 (-⟪z, ξ⟫_ℝ) : Circle) : ℂ) = planeWave ξ z := by
  rw [Real.fourierChar_apply, planeWave, pwL_apply, real_inner_comm]
  congr 1; push_cast; ring
