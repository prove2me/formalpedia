-- Prove2me | solution 1 for SeveralComplexVariables.mem_closedPolydisc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:32:14.832112+00:00
-- url     : https://prove2.me/submissions/8897894b-4e37-42c3-9f86-a4218398e215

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
theorem _root_.solution {n : ℕ} {c z : Fin n → ℂ} {R : ℝ} :
    z ∈ closedPolydisc c R ↔ ∀ i, z i ∈ closedBall (c i) R := by
  simp [closedPolydisc]
end SeveralComplexVariables
