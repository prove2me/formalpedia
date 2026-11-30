-- Prove2me | solution 1 for abs_log_le_log_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:41.041157+00:00
-- url     : https://prove2.me/submissions/5a647b4f-cde6-4268-8e7d-20e956e51dd1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : |Real.log x| ≤ Real.log 2 := by
  rcases le_or_gt 1 x with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    exact Real.log_le_log (by linarith) h2
  · rw [abs_of_neg (Real.log_neg (by linarith) h)]
    have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    linarith
