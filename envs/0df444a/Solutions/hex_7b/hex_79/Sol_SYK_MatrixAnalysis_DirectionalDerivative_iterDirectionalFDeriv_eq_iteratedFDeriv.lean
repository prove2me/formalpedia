-- Prove2me | solution 1 for SYK.MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv_eq_iteratedFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:26.5959+00:00
-- url     : https://prove2.me/submissions/f083a59c-917e-49ce-b77b-38a079073fbb

module
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one



set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
open SYK.MatrixAnalysis.DirectionalDerivative
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace SYK.MatrixAnalysis.DirectionalDerivative
theorem _root_.solution (f : E → F) (hf : ContDiff ℝ ⊤ f)
    (dirs : List E) (x : E) :
    iterDirectionalFDeriv f dirs x = iteratedFDeriv ℝ dirs.length f x (fun i => dirs.get i) := by
  induction dirs generalizing x with
  | nil => simp [iterDirectionalFDeriv]
  | cons v vs ih =>
    have hfun : (fun y => iterDirectionalFDeriv f vs y) =
        fun y => iteratedFDeriv ℝ vs.length f y (fun i => vs.get i) := funext ih
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ vs.length f) x :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) x
    simp only [iterDirectionalFDeriv]
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hdiff]
    change _ = iteratedFDeriv ℝ (vs.length + 1) f x (fun i => (v :: vs).get i)
    rw [iteratedFDeriv_succ_apply_left]
    rfl
end SYK.MatrixAnalysis.DirectionalDerivative
