-- Prove2me | solution 1 for DirichletTransform.dist_carlsonAffineForm_le_norm_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:19.434097+00:00
-- url     : https://prove2.me/submissions/e364d9aa-c2a5-4f0b-859e-6d3c36a09345

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply
public import Theorems.hex_6b.hex_1d.Thm_DirichletTransform_norm_carlsonAffineFormCLM_le_one

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z w : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    dist (carlsonAffineForm w u) (carlsonAffineForm z u) ≤ ‖w - z‖ := by
  rw [← carlsonAffineFormCLM_apply u w, ← carlsonAffineFormCLM_apply u z]
  rw [dist_eq_norm, ← map_sub]
  calc
    ‖carlsonAffineFormCLM u (w - z)‖ ≤ ‖carlsonAffineFormCLM u‖ * ‖w - z‖ :=
      (carlsonAffineFormCLM u).le_opNorm _
    _ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right
      (norm_carlsonAffineFormCLM_le_one hu) (norm_nonneg _)
    _ = ‖w - z‖ := one_mul _
end DirichletTransform
