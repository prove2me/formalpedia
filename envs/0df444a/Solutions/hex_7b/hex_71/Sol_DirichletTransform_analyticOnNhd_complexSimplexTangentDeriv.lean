-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_complexSimplexTangentDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:08:54.382921+00:00
-- url     : https://prove2.me/submissions/eb87ca0e-e945-4424-a1fc-0d240b5bee0c

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {W : Set ((κ → ℂ) × (ι → ℂ))} {H : ((κ → ℂ) × (ι → ℂ)) → ℂ}
    (hH : AnalyticOnNhd ℂ H W) (j i : ι) :
    AnalyticOnNhd ℂ (complexSimplexTangentDeriv j i H) W := by
  unfold complexSimplexTangentDeriv
  exact (ContinuousLinearMap.apply ℂ ℂ
    ((0, Pi.single j 1 - Pi.single i 1) : (κ → ℂ) × (ι → ℂ))).comp_analyticOnNhd hH.fderiv
end DirichletTransform
