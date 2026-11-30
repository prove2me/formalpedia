-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:50:58.705573+00:00
-- url     : https://prove2.me/submissions/e6cd2be5-b37e-4553-9c15-9d727b8c56e8

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Theorems.hex_cd.hex_7c.Thm_DirichletTransform_hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
public import Theorems.hex_92.hex_05.Thm_DirichletTransform_mul_regDirichletIntegral_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i : ι) :
    carlsonPartialDeriv i (fun w => regCarlsonDirichletAverage b w f) z =
      b i * regCarlsonDirichletAverage (addDirichletUnit b i) z (deriv f) := by
  rw [carlsonPartialDeriv,
    (hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
      hΩopen hΩconv hf hb hz i).deriv]
  exact (mul_regDirichletIntegral_addDirichletUnit hb i
    (fun u => deriv f (carlsonAffineForm z u))).symm
end DirichletTransform
