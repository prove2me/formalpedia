-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:58.540951+00:00
-- url     : https://prove2.me/submissions/6a38a5a9-10fa-4fbf-852e-35b9dd0e1880

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Theorems.hex_11.hex_6c.Thm_DirichletTransform_hasDerivAt_regCarlsonResolvent

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonResolvent n b z) ((convexHull ℝ (Set.range z))ᶜ) := by
  apply DifferentiableOn.analyticOnNhd _
    ((Set.finite_range z).isCompact_convexHull ℝ).isClosed.isOpen_compl
  intro s hs
  exact (hasDerivAt_regCarlsonResolvent n hb z hs).differentiableAt.differentiableWithinAt
end DirichletTransform
