-- Prove2me | solution 1 for eq_zero_of_abs_le_mul_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:18.588935+00:00
-- url     : https://prove2.me/submissions/d8a6877a-5adc-433b-b87f-923eca48c6b1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {x c : ℝ} (hc : 0 ≤ c) (h : ∀ ε > 0, |x| ≤ c * ε) : x = 0 := by
  by_contra hx
  have hxp : 0 < |x| := abs_pos.2 hx
  have := h (|x| / (c + 1)) (by positivity)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
  nlinarith
