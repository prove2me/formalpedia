-- Prove2me | solution 1 for SeveralComplexVariables.polydiscCauchySeries_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:14.185538+00:00
-- url     : https://prove2.me/submissions/e2f3353b-83ec-4212-8a86-fd67f27a712d

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_07.hex_8b.Thm_SeveralComplexVariables_multiIndexMonomial_apply
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d n : ℕ} (f : (Fin d → ℂ) → E)
    (c h : Fin d → ℂ) (R : ℝ) :
    polydiscCauchySeries f c R n (fun _ => h) =
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) • polydiscCauchyCoeff f c R m := by
  simp [polydiscCauchySeries, multiIndexMonomial_apply]
end SeveralComplexVariables
