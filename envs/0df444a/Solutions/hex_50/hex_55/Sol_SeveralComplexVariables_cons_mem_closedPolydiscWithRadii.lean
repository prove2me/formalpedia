-- Prove2me | solution 1 for SeveralComplexVariables.cons_mem_closedPolydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:02.052278+00:00
-- url     : https://prove2.me/submissions/bad04562-06ac-4d51-a87f-4d9b0b8ad327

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
theorem _root_.solution {n : ℕ} {c : Fin (n + 1) → ℂ}
    {r : Fin (n + 1) → ℝ} {x : ℂ} {y : Fin n → ℂ}
    (hx : x ∈ closedBall (c 0) (r 0))
    (hy : y ∈ closedPolydiscWithRadii (c ∘ Fin.succ) (r ∘ Fin.succ)) :
    Fin.cons x y ∈ closedPolydiscWithRadii c r := by
  intro i _
  refine Fin.cases ?_ ?_ i
  · simpa using hx
  · intro j
    simpa using hy j (mem_univ _)
end SeveralComplexVariables
