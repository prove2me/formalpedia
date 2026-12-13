-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rightContinuousProgressive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.441953+00:00
-- url     : https://prove2.me/submissions/f53cc4e4-2209-4525-8598-a17c4859ee4d

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    IsStronglyProgressive 𝓕 U := by
  intro i
  let W (t : ℝ≥0) (ω : Ω) := U (min t i) ω
  have hw (t : ℝ≥0) : Measurable[𝓕 i] (W t) :=
    (hU (min t i)).mono (𝓕.mono (min_le_right _ _)) le_rfl
  have hr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => W s ω) (Ici t) t := by
    exact (hR ω (min t i)).comp (f := fun s : ℝ≥0 => min s i) ((continuous_id.min continuous_const).continuousWithinAt)
      (fun s hs => min_le_min_right i (mem_Ici.mp hs))
  have hM := @rightContinuous_measurable_sections_joint_evaluation Ω (𝓕 i) W hw hr
  have hC : Measurable[(Subtype.instMeasurableSpace.prod (𝓕 i)),
      ((inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 i))]
      (fun p : Iic i × Ω => ((p.1 : ℝ≥0),p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h := (hM.comp hC).stronglyMeasurable
  have hEq : (Function.uncurry W ∘ fun p : Iic i × Ω => ((p.1 : ℝ≥0),p.2)) =
      fun p : Iic i × Ω => U p.1 p.2 := by
    funext p
    change U (min (p.1 : ℝ≥0) i) p.2 = U p.1 p.2
    rw [min_eq_left (mem_Iic.mp p.1.2)]
  exact hEq ▸ h
