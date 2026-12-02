-- Prove2me | solution 1 for Besicovitch.Example.measurable_squareWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:56.581774+00:00
-- url     : https://prove2.me/submissions/1f4324a8-cde1-4eee-983d-670466e507ac

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Theorems.hex_fc.hex_76.Thm_Besicovitch_Example_measurable_cellIndex

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Topology
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : Measurable (squareWave n) := by
  unfold squareWave
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_cellIndex n) (show MeasurableSet {i : ℤ | Even i} from trivial)
end Besicovitch.Example
