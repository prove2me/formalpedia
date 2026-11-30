-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_cpow_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:15:11.279593+00:00
-- url     : https://prove2.me/submissions/a9be6898-016b-4773-9179-80c36517db6f

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (u : ι → ℝ)
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ carlsonAffineForm z u ^ t)
      carlsonRVariableDomain := by
  intro z hz
  have haffine : AnalyticAt ℂ (carlsonAffineForm · u) z := by
    unfold carlsonAffineForm
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt z)
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ t) (carlsonAffineForm z u) := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem
      (carlsonAffineForm_mem_slitPlane hz hu)] with w hw
    exact (differentiableAt_id.cpow_const hw)
  exact hpow.comp_of_eq haffine rfl
end DirichletTransform
