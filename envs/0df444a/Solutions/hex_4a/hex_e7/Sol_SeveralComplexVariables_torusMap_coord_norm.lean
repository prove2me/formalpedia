-- Prove2me | solution 1 for SeveralComplexVariables.torusMap_coord_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.734542+00:00
-- url     : https://prove2.me/submissions/e0b967d8-61bf-4749-9e8c-ef640abf62f6

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c (fun _ => R) θ i - c i‖ = R := by
  simp [torusMap, abs_of_nonneg hR]
end SeveralComplexVariables
