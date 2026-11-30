-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_comp_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:25:09.553791+00:00
-- url     : https://prove2.me/submissions/7dbeeed1-1f6d-4776-91ac-291880a8d8b4

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Theorems.hex_39.hex_b1.Thm_DirichletTransform_carlsonAffineForm_affine
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) (f : ℂ → ℂ) (a t : ℂ) :
    regCarlsonDirichletAverage b z (fun w ↦ f (a * w + t)) =
      regCarlsonDirichletAverage b (fun i ↦ a * z i + t) f := by
  unfold regCarlsonDirichletAverage
  apply regDirichletIntegral_congr
  intro u hu
  change f (a * carlsonAffineForm z u + t) =
    f (carlsonAffineForm (fun i ↦ a * z i + t) u)
  rw [carlsonAffineForm_affine hu]
end DirichletTransform
