-- Prove2me | solution 1 for DirichletTransform.norm_carlsonAffineFormCLM_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:16.532782+00:00
-- url     : https://prove2.me/submissions/f981b288-6125-426c-8027-35e6c5460091

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) : ‖carlsonAffineFormCLM u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [carlsonAffineFormCLM_apply]
  calc
    ‖carlsonAffineForm z u‖ ≤ ∑ i, u i * ‖z i‖ := by
      unfold carlsonAffineForm
      calc
        ‖∑ i, (u i : ℂ) * z i‖ ≤ ∑ i, ‖(u i : ℂ) * z i‖ := norm_sum_le _ _
        _ = ∑ i, u i * ‖z i‖ := by
          apply Finset.sum_congr rfl
          intro i _
          simp [Real.norm_eq_abs, abs_of_nonneg (hu.1 i)]
    _ ≤ ∑ i, u i * ‖z‖ := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (hu.1 i)
    _ = ‖z‖ := by rw [← Finset.sum_mul, hu.2, one_mul]
    _ = 1 * ‖z‖ := by rw [one_mul]
end DirichletTransform
