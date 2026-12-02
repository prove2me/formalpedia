-- Prove2me | solution 1 for BareFunction.aestronglyMeasurable_pi_of_components
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:32:59.894641+00:00
-- url     : https://prove2.me/submissions/f05f3157-a6d5-4730-8770-0e4e58c3d9d5

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
namespace BareFunction
theorem _root_.solution
    {F : α → (Fin d → ℝ)}
    (hF_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable F μ :=
  (aemeasurable_pi_iff.mpr fun i => (hF_comp i).aemeasurable).aestronglyMeasurable
end BareFunction
