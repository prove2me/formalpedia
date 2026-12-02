-- Prove2me | solution 1 for Besicovitch.Example.measurableSet_besicovitchSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:06.142611+00:00
-- url     : https://prove2.me/submissions/ef1877b8-af77-43aa-9e60-72dc95c4fa98

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_76.hex_7d.Thm_Besicovitch_Example_mem_besicovitchSet_iff
public import Theorems.hex_af.hex_63.Thm_Besicovitch_Example_measurable_besicovitchFun


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution : MeasurableSet besicovitchSet := by
  have hset : besicovitchSet =
      {p : Plane | p 0 ∈ Icc (0:ℝ) 1} ∩ {p : Plane | p 1 = besicovitchFun (p 0)} :=
    Set.ext fun _ ↦ mem_besicovitchSet_iff
  have h0 : Measurable fun p : Plane ↦ p 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have h1 : Measurable fun p : Plane ↦ p 1 := (PiLp.continuous_apply 2 _ 1).measurable
  rw [hset]
  exact (h0 measurableSet_Icc).inter
    (measurableSet_eq_fun h1 (measurable_besicovitchFun.comp h0))
end Besicovitch.Example
