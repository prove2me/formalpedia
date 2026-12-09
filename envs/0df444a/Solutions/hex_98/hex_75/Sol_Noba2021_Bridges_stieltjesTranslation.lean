-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:24:34.751533+00:00
-- url     : https://prove2.me/submissions/ac3c6dca-6648-4fd0-b0f1-e72c4d4abf02

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (s : ℝ) :
    ∃ B : StieltjesFunction ℝ, (∀ t, B t = A (s+t)) ∧
      B.measure = A.measure.map (fun t => t-s) := by
  let B : StieltjesFunction ℝ :=
    ⟨fun t => A (s+t),fun _ _ h => A.mono (add_le_add_right h s),fun t =>
      (A.right_continuous (s+t)).comp (f := fun u : ℝ => s+u) (g := A)
        (continuous_const.add continuous_id).continuousWithinAt
        (fun u hu => mem_Ici.mpr (add_le_add_right (mem_Ici.mp hu) s))⟩
  refine ⟨B,fun _ => rfl,?_⟩
  apply Measure.ext_of_Ioc
  intro l r hlr
  rw [B.measure_Ioc,Measure.map_apply (f := fun t : ℝ => t-s) (measurable_id.sub_const s) measurableSet_Ioc]
  change ENNReal.ofReal (A (s+r)-A (s+l)) = A.measure ((fun t : ℝ => t-s) ⁻¹' Ioc l r)
  have he : (fun t : ℝ => t-s) ⁻¹' Ioc l r = Ioc (s+l) (s+r) := by
    ext t
    change (l < t-s ∧ t-s ≤ r) ↔ (s+l < t ∧ t ≤ s+r)
    constructor <;> (rintro ⟨h₁,h₂⟩; exact ⟨by linarith, by linarith⟩)
  rw [he,A.measure_Ioc]
