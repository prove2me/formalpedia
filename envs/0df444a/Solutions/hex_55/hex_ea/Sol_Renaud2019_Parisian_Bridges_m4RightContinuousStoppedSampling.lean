-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4RightContinuousStoppedSampling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:05:14.836556+00:00
-- url     : https://prove2.me/submissions/f94ff8a9-515a-4bee-8f5f-21cc915fab1b

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An adapted right-continuous process sampled at an arbitrary finite
stopping node is measurable with respect to the stopped history. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (s : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0))) :
    Measurable[hS.measurableSpace] (fun ω => U (s ω) ω) := by
  have hp : IsStronglyProgressive 𝓕 U := by
    intro t
    let V (r : ℝ≥0) (ω : Ω) := U (min r t) ω
    have hV (r : ℝ≥0) : Measurable[𝓕 t] (V r) :=
      (hA (min r t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
    have hVR (ω : Ω) (r : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici r) r := by
      have hh : MapsTo (fun u : ℝ≥0 => min u t) (Ici r) (Ici (min r t)) :=
        fun u hu => min_le_min (show r ≤ u from hu) le_rfl
      have hcts : Continuous (fun u : ℝ≥0 => min u t) := continuous_id.min continuous_const
      exact (hR ω (min r t)).comp (f := fun u : ℝ≥0 => min u t) hcts.continuousWithinAt hh
    have hj := @rightContinuous_measurable_sections_joint_evaluation Ω (𝓕 t) V hV hVR
    letI : MeasurableSpace Ω := 𝓕 t
    have H : Measurable (fun z : Iic t × Ω => V z.1 z.2) :=
      hj.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    change StronglyMeasurable (fun z : Iic t × Ω => U z.1 z.2)
    have hEq : (fun z : Iic t × Ω => V z.1 z.2) = (fun z : Iic t × Ω => U z.1 z.2) := by
      funext z
      simp only [V,min_eq_left (show (z.1 : ℝ≥0) ≤ t from z.1.2)]
    simpa only [hEq] using H.stronglyMeasurable
  have H := measurable_stoppedValue hp hS
  have he : stoppedValue U (fun ω => (s ω : WithTop ℝ≥0)) = (fun ω => U (s ω) ω) := by
    ext ω
    simp only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top]
    rfl
  rwa [he] at H
