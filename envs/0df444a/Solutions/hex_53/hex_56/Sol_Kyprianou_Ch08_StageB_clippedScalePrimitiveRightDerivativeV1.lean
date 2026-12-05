-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.clippedScalePrimitiveRightDerivativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:10.943257+00:00
-- url     : https://prove2.me/submissions/054287d8-430b-4439-adab-f36896afef8f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hNeg : ∀ t < 0, W t = 0) (x y : ℝ) :
    HasDerivWithinAt (fun v : ℝ => ∫ u in (0 : ℝ)..(max (v-x) 0), W u)
      (W (y-x)) (Ici y) y := by
  by_cases h : x ≤ y
  · have hn : 0 ≤ y-x := sub_nonneg.mpr h
    have hI : IntervalIntegrable W volume 0 (y-x) :=
      ContinuousOn.intervalIntegrable_of_Icc hn (hW.mono (fun _ hu => hu.1))
    have hSub : Ioi (y-x) ⊆ Ici (0 : ℝ) := fun _ hb => hn.trans (le_of_lt hb)
    have hC : ContinuousWithinAt W (Ioi (y-x)) (y-x) :=
      (hW (y-x) (Set.mem_Ici.mpr hn)).mono hSub
    have hW2 : ContinuousOn W (Ioi (y-x)) := hW.mono hSub
    have hD := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Ici (y-x)) (t := Ioi (y-x)) hI
      (hW2.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi (y-x)) hC
    have hShift : HasDerivWithinAt (fun v : ℝ => v-x) 1 (Ici y) y :=
      (((hasDerivAt_id y).sub_const x).hasDerivWithinAt :
        HasDerivWithinAt (fun v : ℝ => v-x) 1 (Ici y) y)
    have hMaps : MapsTo (fun v : ℝ => v-x) (Ici y) (Ici (y-x)) :=
      fun _ hv => Set.mem_Ici.mpr (sub_le_sub_right hv x)
    have hComp := hD.comp y hShift hMaps
    simp only [mul_one,Function.comp_def] at hComp
    apply hComp.congr_of_mem _ (Set.mem_Ici.mpr (le_refl y))
    intro v hv
    rw [max_eq_left (sub_nonneg.mpr (h.trans hv))]
  · have hlt : y < x := lt_of_not_ge h
    rw [hNeg _ (sub_neg.mpr hlt)]
    apply (hasDerivWithinAt_const y (Ici y) (0 : ℝ)).congr_of_eventuallyEq_of_mem _
      (Set.mem_Ici.mpr (le_refl y))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with v hv
    rw [max_eq_right (sub_nonpos.mpr (show v < x from hv).le)]
    exact intervalIntegral.integral_same
