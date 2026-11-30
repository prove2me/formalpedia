-- Prove2me | solution 1 for SeveralComplexVariables.closedPolydiscWithRadii_subset_polydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:31:52.434307+00:00
-- url     : https://prove2.me/submissions/9e6df2f3-1989-4311-8a01-151418fce72b

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} (c : ι → ℂ)
    {r s : ι → ℝ} (hrs : ∀ i, r i < s i) :
    closedPolydiscWithRadii c r ⊆ polydiscWithRadii c s := by
  intro z hz
  exact mem_polydiscWithRadii.mpr fun i => (mem_closedPolydiscWithRadii.mp hz i).trans_lt (hrs i)
end SeveralComplexVariables
