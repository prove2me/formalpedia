-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.concave_average_on_positive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:17:40.884666+00:00
-- url     : https://prove2.me/submissions/f0d76271-0145-4da3-af48-b0230a94a803

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (F : ℝ → ℝ → ℝ)
    (hTime : ∀ q > 0, Continuous (F q))
    (hConc : ∀ s ∈ Icc (0:ℝ) 1, ConcaveOn ℝ (Ioi 0) (fun q => F q s)) :
    ConcaveOn ℝ (Ioi 0) (fun q => ∫ s in (0:ℝ)..1, F q s) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * (∫ s in (0:ℝ)..1, F x s) + b * (∫ s in (0:ℝ)..1, F y s) ≤
    ∫ s in (0:ℝ)..1, F (a*x + b*y) s
  have hxy : 0 < a*x + b*y := (convex_Ioi (0:ℝ) hx hy ha hb hab : a • x + b • y ∈ Ioi 0)
  have hX := ((hTime x hx).const_mul a).intervalIntegrable (μ := volume) 0 1
  have hY := ((hTime y hy).const_mul b).intervalIntegrable (μ := volume) 0 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hX hY]
  exact intervalIntegral.integral_mono_on zero_le_one (hX.add hY)
    ((hTime _ hxy).intervalIntegrable (μ := volume) 0 1) (fun s hs => (hConc s hs).2 hx hy ha hb hab)

