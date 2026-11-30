-- Prove2me | solution 1 for DirichletTransform.exists_isRegCarlsonContinuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:51:32.763862+00:00
-- url     : https://prove2.me/submissions/663e6efa-81b9-4669-82da-ebb22b734ff0

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_b4.hex_5d.Thm_DirichletTransform_exists_entire_regDirichletContinuation_of_contDiffNear


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) {z : ι → ℂ} (hz : Set.range z ⊆ Ω) :
    ∃ G, IsRegCarlsonContinuation f z G := by
  apply exists_entire_regDirichletContinuation_of_contDiffNear
  intro N
  have haffine : ContDiff ℝ N (fun u : ι → ℝ => carlsonAffineForm z u) := by
    unfold carlsonAffineForm
    exact ContDiff.sum fun i _ =>
      (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff).mul contDiff_const
  refine ⟨carlsonAffineForm z ⁻¹' Ω, hΩopen.preimage (continuous_carlsonAffineForm z),
    fun u hu => convexHull_min hz hΩconv (carlsonAffineForm_mem_convexHull z hu), ?_⟩
  exact (hf.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp haffine.contDiffOn
    (fun _ hu => hu)
end DirichletTransform
