-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:15:53.435227+00:00
-- url     : https://prove2.me/submissions/09f1f472-59bc-496f-98b3-ff82a0eda8ab

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_c3.hex_d8.Thm_DirichletTransform_regDirichletIntegral_mvPolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonDirichletAverage b z (fun w ↦ w ^ n) = regCarlsonR n z b := by
  unfold regCarlsonDirichletAverage
  change regDirichletIntegral b (fun u ↦ carlsonAffineForm z u ^ n) =
    regDirichletMvPolynomialTransform (carlsonPowerPolynomial n z) b
  rw [← regDirichletIntegral_mvPolynomial b hb (carlsonPowerPolynomial n z)]
  congr 1
  funext u
  exact (eval_carlsonPowerPolynomial n z u).symm
end DirichletTransform
