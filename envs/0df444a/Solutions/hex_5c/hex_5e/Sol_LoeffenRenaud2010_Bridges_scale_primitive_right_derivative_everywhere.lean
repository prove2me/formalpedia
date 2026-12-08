-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_primitive_right_derivative_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:58.168694+00:00
-- url     : https://prove2.me/submissions/488ecea2-3cc9-42ef-819d-70ddfd69706d

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hM : Monotone W)
    (hC : ContinuousOn W (Ici 0)) (hneg : ∀ z < 0, W z = 0) :
    ∀ x : ℝ, HasDerivWithinAt (LoeffenRenaud2010.integratedScale W) (W x) (Ici x) x := by
  intro x
  have hc : ContinuousWithinAt W (Ici x) x := by
    by_cases hx : 0 ≤ x
    · exact (hC x hx).mono (Ici_subset_Ici.mpr hx)
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (a := (0 : ℝ)) (lt_of_not_ge hx))] with z hz
        exact hneg z hz
      · exact hneg x (lt_of_not_ge hx)
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x)
    hM.intervalIntegrable hM.measurable.stronglyMeasurable.stronglyMeasurableAtFilter (hc.mono Ioi_subset_Ici_self)
