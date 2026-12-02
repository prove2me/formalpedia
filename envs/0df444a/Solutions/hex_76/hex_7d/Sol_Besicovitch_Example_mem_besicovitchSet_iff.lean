-- Prove2me | solution 1 for Besicovitch.Example.mem_besicovitchSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:12.570799+00:00
-- url     : https://prove2.me/submissions/2abbe344-423b-4db5-a8e2-94319c350145

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_27.hex_b3.Thm_Besicovitch_Example_graphMap_eq_of_apply_one
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {p : Plane} :
    p ∈ besicovitchSet ↔ p 0 ∈ Icc (0:ℝ) 1 ∧ p 1 = besicovitchFun (p 0) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · rintro ⟨h0, h1⟩
    exact ⟨p 0, h0, graphMap_eq_of_apply_one h1⟩
end Besicovitch.Example
