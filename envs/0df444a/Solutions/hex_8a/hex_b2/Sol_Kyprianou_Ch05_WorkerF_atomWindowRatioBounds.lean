-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomWindowRatioBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:05.595208+00:00
-- url     : https://prove2.me/submissions/808c21a0-a7df-4ae2-a082-cef6b2ef1986

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Convert integrated creeping window bounds into normalised pointwise bounds. -/
theorem solution
    (p H : ℝ → ℝ) (d c h x : ℝ) (hh : 0 < h) (hc : 0 < c)
    (hH : 0 < H x)
    (hF : h*c*p x ≤ d*(H x-H (x+h)))
    (hB : c*d*(H (x-h)-H x) ≤ h*p x) :
    c*d*((H (x-h)/H x)-1)/h ≤ p x/H x ∧
    p x/H x ≤ d*(1-H (x+h)/H x)/(h*c) := by
  constructor
  · apply (div_le_iff₀ hh).2
    have hb := (div_le_div_iff_of_pos_right hH).2 hB
    convert hb using 1 <;> field_simp [ne_of_gt hH] <;> ring
  · apply (le_div_iff₀ (mul_pos hh hc)).2
    have hf := (div_le_div_iff_of_pos_right hH).2 hF
    convert hf using 1 <;> field_simp [ne_of_gt hH] <;> ring
