-- Prove2me | solution 1 for SeveralComplexVariables.continuous_torusMapWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:41.457881+00:00
-- url     : https://prove2.me/submissions/f27e8119-126a-4772-967e-504519f3a711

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
theorem _root_.solution {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) :
    Continuous (torusMap c r) := by
  apply continuous_pi
  intro i
  simp only [torusMap]
  fun_prop
end SeveralComplexVariables
