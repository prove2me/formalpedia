-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regDirichletMvPolynomialTransform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:02:16.187157+00:00
-- url     : https://prove2.me/submissions/e0c9b9e2-eb87-4897-8b23-43be27505db3

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Theorems.hex_ef.hex_2b.Thm_DirichletTransform_analyticOnNhd_regDirichletMonomialTransform

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
set_option backward.isDefEq.respectTransparency false
namespace DirichletTransform
theorem _root_.solution (p : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ (regDirichletMvPolynomialTransform p) Set.univ := by
  intro b _
  unfold regDirichletMvPolynomialTransform
  apply Finset.analyticAt_fun_sum
  intro m _
  exact analyticAt_const.mul
    (analyticOnNhd_regDirichletMonomialTransform (m : ι → ℕ) b (Set.mem_univ b))
end DirichletTransform
