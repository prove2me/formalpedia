-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.potentialCumulativeZeroRight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:46.097893+00:00
-- url     : https://prove2.me/submissions/37e8655d-67a5-4139-841f-18ce6cba7fdf

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Continuity from above at the origin gives vanishing cumulative potential mass whenever the nonpositive half-line has zero mass. -/
theorem solution
    (V : Measure ℝ) [IsFiniteMeasure V] (hV : V (Iic 0) = 0) :
    Tendsto (fun x : ℝ => (V (Iic x)).toReal) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hi : (⋂ r > (0 : ℝ), Iic r) = Iic 0 := by
    ext z
    simp only [mem_iInter,mem_Iic]
    constructor
    · intro h
      by_contra! hz
      have hhalf := h (z/2) (by linarith)
      linarith
    · intro h r hr
      exact h.trans hr.le
  have h := tendsto_measure_biInter_gt (μ := V) (a := (0 : ℝ))
    (s := fun r => Iic r) (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hij => Iic_subset_Iic.mpr hij) ⟨1,zero_lt_one,measure_ne_top _ _⟩
  rw [hi,hV] at h
  simpa only [Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
