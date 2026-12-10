-- Prove2me | solution 1 for Mata2024.Bridges.aVScaleDerivativePositiveUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:37:37.850386+00:00
-- url     : https://prove2.me/submissions/2721154b-2c2c-4f23-b90a-9e72cfdb854e

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_49.hex_ac.Thm_AvramDividend_Classical_unbounded_esscher_excursion_integrated_scale_representation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (q x : ℝ) (hq : 0<q) (hx : 0<x) (W : ℝ→ℝ)
    (hW : IsScaleFunction L q W) (hV : ¬L.BoundedVariation) (hPx : 0<W x) :
    0<deriv W x := by
  obtain ⟨φ,μ,hφ,_,_,hm,hR⟩ :=
    unbounded_esscher_excursion_integrated_scale_representation L q hq W hW hV
  let ψ (t : ℝ) := φ+μ.real (Ici t)
  let a := x/2
  have ha : 0<a := by dsimp [a]; positivity
  have hax : a<x := by dsimp [a]; linarith
  have hc : ContinuousOn ψ (Ioi 0) := continuousOn_const.add hm
  have hi : IntervalIntegrable ψ volume a x :=
    (hc.mono (show Icc a x⊆Ioi (0:ℝ) from fun y hy => ha.trans_le hy.1)).intervalIntegrable_of_Icc hax.le
  have hC := (hc x hx).continuousAt (Ioi_mem_nhds hx)
  have hm' : Antitone (fun t : ℝ => μ (Ici t)) := fun a b hab => measure_mono (Ici_subset_Ici.mpr hab)
  have hMeas : Measurable ψ := measurable_const.add (ENNReal.measurable_toReal.comp hm'.measurable)
  have hD := intervalIntegral.integral_hasDerivAt_right hi
    hMeas.aestronglyMeasurable.stronglyMeasurableAtFilter hC
  have H := hD.exp.const_mul (W a)
  have hEq : (fun y => W a*Real.exp (∫ t in a..y,ψ t)) =ᶠ[𝓝 x] W := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact (hR a y ha hy.le).symm
  have H' := H.congr_of_eventuallyEq hEq.symm
  rw [H'.deriv]
  rw [← mul_assoc,← hR a x ha hax.le]
  exact mul_pos hPx (add_pos_of_pos_of_nonneg hφ ENNReal.toReal_nonneg)
