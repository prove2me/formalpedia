-- Prove2me | solution 2 for Noba2018.Periodic.wbarNonpositive
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:52:12.434486+00:00
-- url     : https://prove2.me/submissions/fa7d18c4-14cf-444a-b4f1-0cbd11c47d3e

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ) (hV : ∀ s < 0, V s = 0) (x : ℝ) (hx : x ≤ 0) :
    Wbar V x = 0 := by
  unfold Wbar
  have h : (∫ y in (0 : ℝ)..x, V y) = ∫ _y in (0 : ℝ)..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [Set.uIoo_of_ge hx] at hy
    exact hV y hy.2
  simp [h]
