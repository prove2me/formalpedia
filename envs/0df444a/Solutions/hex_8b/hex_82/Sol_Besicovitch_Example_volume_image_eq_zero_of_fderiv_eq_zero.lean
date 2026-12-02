-- Prove2me | solution 1 for Besicovitch.Example.volume_image_eq_zero_of_fderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:36.324392+00:00
-- url     : https://prove2.me/submissions/38388fc1-bc80-488e-ba74-7572ec6a3cda

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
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
theorem _root_.solution {f₁ : ℝ → ℝ} {S : Set ℝ}
    (hS : ∀ t ∈ S, DifferentiableAt ℝ f₁ t ∧ fderiv ℝ f₁ t = 0) :
    volume (f₁ '' S) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun t ↦ fderiv ℝ f₁ t)
    (fun t ht ↦ (hS t ht).1.hasFDerivAt.hasFDerivWithinAt)
    (fun t ht ↦ by rw [(hS t ht).2]; simp)
end Besicovitch.Example
