-- Prove2me | solution 1 for BareFunction.eLpNorm_pi_component_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:32:57.869438+00:00
-- url     : https://prove2.me/submissions/f45d3ab2-a17f-4a38-b87b-3298ab208adc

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
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (i : Fin d) :
    eLpNorm (fun x => F x i) p μ ≤ eLpNorm F p μ :=
  eLpNorm_mono fun x => norm_le_pi_norm (f := F x) i
end BareFunction
