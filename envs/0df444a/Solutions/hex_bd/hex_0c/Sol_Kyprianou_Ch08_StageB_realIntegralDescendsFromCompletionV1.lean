-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.realIntegralDescendsFromCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:08.694574+00:00
-- url     : https://prove2.me/submissions/380d50ee-9137-46ed-957f-b8bd63ff9edd

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f P.completion) :
    Integrable f P ∧ (∫ ω, f ω ∂P.completion) = (∫ ω, f ω ∂P) := by
  let j : NullMeasurableSpace Ω P → Ω := fun ω => ω
  let fc : NullMeasurableSpace Ω P → ℝ := fun ω => f ω
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hmap : Measure.map j P.completion = P := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have hfc : Integrable fc P.completion := hf
  have hMc : Measurable fc := hfc.aemeasurable.nullMeasurable.measurable_of_complete
  have hF : AEMeasurable f P :=
    (show NullMeasurable f P from hMc).aemeasurable
  have hFM : AEStronglyMeasurable f (Measure.map j P.completion) := by
    rw [hmap]
    exact hF.aestronglyMeasurable
  have hI := (integrable_map_measure hFM hj.aemeasurable).2 hfc
  have hEq := integral_map hj.aemeasurable hFM
  rw [hmap] at hI hEq
  exact ⟨hI, hEq.symm⟩
