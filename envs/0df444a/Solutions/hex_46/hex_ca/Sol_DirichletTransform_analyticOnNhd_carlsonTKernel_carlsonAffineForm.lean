-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonTKernel_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:22.689765+00:00
-- url     : https://prove2.me/submissions/6c7d9158-65a7-4eb5-bcb7-a56872d1d963

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_ce.hex_6b.Thm_DirichletTransform_carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain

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
    (u : ι → ℝ) (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ => carlsonTKernel (carlsonAffineForm z u))
      carlsonTVariableDomain := by
  intro z hz
  have haffine : AnalyticAt ℂ (fun z : ι → ℂ => carlsonAffineForm z u) z := by
    unfold carlsonAffineForm
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt z)
  unfold carlsonTKernel
  exact analyticAt_cexp.comp_of_eq
    ((analyticAt_inv
      (carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain hz hu)).comp_of_eq
        haffine rfl) rfl
end DirichletTransform
