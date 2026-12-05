-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.completion_real_integral_agreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:02.237321+00:00
-- url     : https://prove2.me/submissions/dbcc5e62-cd5a-4df5-b6fe-7c7c6e28e4a6

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

/-- A real random variable measured on the completed sample space
    has the same ordinary and nonnegative integrals on the original space. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable (fun w : NullMeasurableSpace Ω P => f w)) :
    (∫ w : NullMeasurableSpace Ω P, f w ∂P.completion) = ∫ w, f w ∂P ∧
    (∫⁻ w : NullMeasurableSpace Ω P, ENNReal.ofReal (f w) ∂P.completion) =
      ∫⁻ w, ENNReal.ofReal (f w) ∂P := by
  let toOrig : NullMeasurableSpace Ω P → Ω := fun w => w
  have hm : Measurable toOrig := fun s hs => hs.nullMeasurableSet
  have he : P.completion.map toOrig = P := by
    ext s hs
    rw [Measure.map_apply hm hs]
    exact P.completion_apply s
  have hN : NullMeasurable f P := fun s hs => hf hs
  have hF : AEMeasurable f P := hN.aemeasurable
  constructor
  · have hfM : AEStronglyMeasurable f (P.completion.map toOrig) := by
      rw [he]
      exact hF.aestronglyMeasurable
    have h := integral_map hm.aemeasurable hfM
    rw [he] at h
    exact h.symm
  · have hfM : AEMeasurable (fun w => ENNReal.ofReal (f w)) (P.completion.map toOrig) := by
      rw [he]
      exact hF.ennreal_ofReal
    have h := lintegral_map' hfM hm.aemeasurable
    rw [he] at h
    exact h.symm
