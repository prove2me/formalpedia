-- Prove2me | solution 1 for DirichletTransform.continuousOn_carlsonCauchyKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:16:44.876573+00:00
-- url     : https://prove2.me/submissions/8ad8933b-372b-4f0f-b4dd-15c85555f214

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_bc.hex_c6.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ) :
    ContinuousOn (fun p : ℂ × (ι → ℝ) => carlsonCauchyKernel n z p.2 p.1)
      ((convexHull ℝ (Set.range z))ᶜ ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι) := by
  exact (continuous_fst.sub ((continuous_carlsonAffineForm z).comp
    continuous_snd)).continuousOn.zpow₀ _ (fun p hp =>
      Or.inl (sub_carlsonAffineForm_ne_zero hp.1 hp.2))
end DirichletTransform
