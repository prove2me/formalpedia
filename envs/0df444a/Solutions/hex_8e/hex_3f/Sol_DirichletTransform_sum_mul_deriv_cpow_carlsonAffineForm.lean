-- Prove2me | solution 1 for DirichletTransform.sum_mul_deriv_cpow_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:15:37.021137+00:00
-- url     : https://prove2.me/submissions/5a70e32c-b606-4ea2-b6df-9b56dc539913

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Theorems.hex_cd.hex_b7.Thm_DirichletTransform_hasDerivAt_cpow_carlsonAffineForm_update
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
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ∑ i, z i * deriv (fun w ↦ carlsonAffineForm (Function.update z i w) u ^ t) (z i) =
      t * carlsonAffineForm z u ^ t := by
  simp_rw [(hasDerivAt_cpow_carlsonAffineForm_update t hz hu _).deriv]
  have hne : carlsonAffineForm z u ≠ 0 :=
    slitPlane_ne_zero (carlsonAffineForm_mem_slitPlane hz hu)
  rw [show ∑ i, z i * ((u i : ℂ) *
      (t * carlsonAffineForm z u ^ (t - 1))) =
      (∑ i, (u i : ℂ) * z i) *
        (t * carlsonAffineForm z u ^ (t - 1)) by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [show ∑ i, (u i : ℂ) * z i = carlsonAffineForm z u by rfl]
  calc
    carlsonAffineForm z u * (t * carlsonAffineForm z u ^ (t - 1)) =
        t * (carlsonAffineForm z u ^ (t - 1) * carlsonAffineForm z u) := by ring
    _ = t * carlsonAffineForm z u ^ ((t - 1) + 1) := by
      rw [cpow_add _ _ hne, cpow_one]
    _ = t * carlsonAffineForm z u ^ t := by ring_nf
end DirichletTransform
