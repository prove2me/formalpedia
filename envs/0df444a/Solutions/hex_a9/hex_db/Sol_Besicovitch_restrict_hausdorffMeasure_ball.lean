-- Prove2me | solution 1 for Besicovitch.restrict_hausdorffMeasure_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:35.724807+00:00
-- url     : https://prove2.me/submissions/e6b02656-033e-4f87-8682-4e16475cc64f

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution (s : Set X) (x : X) (r : ℝ) :
    (μH[1].restrict s) (Metric.ball x r) = μH[1] (s ∩ Metric.ball x r) := by
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
end Besicovitch
