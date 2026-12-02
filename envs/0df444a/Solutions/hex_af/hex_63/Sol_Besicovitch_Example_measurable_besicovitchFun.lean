-- Prove2me | solution 1 for Besicovitch.Example.measurable_besicovitchFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:30.190061+00:00
-- url     : https://prove2.me/submissions/6f1a8637-48ed-4b88-afd9-b6a93f8162f2

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Theorems.hex_7a.hex_93.Thm_Besicovitch_Example_measurable_squareWave
public import Theorems.hex_56.hex_95.Thm_Besicovitch_Example_summable_squareWave


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Topology
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution : Measurable besicovitchFun := by
  have hpartial : ∀ N : ℕ,
      Measurable fun x ↦ ∑ n ∈ Finset.range N, squareWave (n + 1) x :=
    fun N ↦ Finset.measurable_sum _ fun n _ ↦ measurable_squareWave (n + 1)
  refine measurable_of_tendsto_metrizable hpartial ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_squareWave x).hasSum.tendsto_sum_nat
end Besicovitch.Example
