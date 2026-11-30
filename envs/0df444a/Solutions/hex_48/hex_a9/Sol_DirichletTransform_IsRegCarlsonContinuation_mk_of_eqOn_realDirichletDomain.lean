-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.mk_of_eqOn_realDirichletDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:57.565881+00:00
-- url     : https://prove2.me/submissions/01582ef6-123a-4f56-89f0-862abf2fcf60

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Theorems.hex_b6.hex_67.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_realDirichletDomain

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution
    {f : ℂ → ℂ} {z : ι → ℂ} {G H : (ι → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G Set.univ) (hH : IsRegCarlsonContinuation f z H)
    (hEq : ∀ b : ι → ℝ, b ∈ mvRealBetaDomain →
      G (fun i ↦ (b i : ℂ)) = H (fun i ↦ (b i : ℂ))) :
    IsRegCarlsonContinuation f z G := by
  have hGH := analyticOnNhd_eq_of_eqOn_realDirichletDomain hG hH.1 hEq
  rw [hGH]
  exact hH
end IsRegCarlsonContinuation
end DirichletTransform
