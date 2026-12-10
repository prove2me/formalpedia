-- Prove2me | solution 1 for Mata2024.Bridges.rightContinuousIntegralAverage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:04:15.69+00:00
-- url     : https://prove2.me/submissions/f55cc1b3-6565-4c27-b65c-e404cf1c8354

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ→ℝ) (hf : Measurable f)
    (hc : ContinuousWithinAt f (Ici 0) 0) :
    Tendsto (fun t => (∫ s in (0:ℝ)..t,f s)/t) (𝓝[>]0) (𝓝 (f 0)) := by
  have hd : HasDerivWithinAt (fun u => ∫ x in (0:ℝ)..u, f x) (f 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (s := Ici 0) (t := Ioi 0) (by simp)
      (hf.stronglyMeasurable.stronglyMeasurableAtFilter) (hc.mono Ioi_subset_Ici_self)
  have h := (hasDerivWithinAt_iff_tendsto_slope.1 hd)
  have h2 : Tendsto (fun t => (∫ s in (0:ℝ)..t,f s)/t) (𝓝[>]0) (𝓝 (f 0)) := by
    have e : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [e] at h
    refine h.congr ?_
    intro t
    simp [slope_def_field, div_eq_inv_mul]
  exact h2
