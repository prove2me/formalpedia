-- Prove2me | solution 1 for DirichletTransform.sub_carlsonAffineForm_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:44.231888+00:00
-- url     : https://prove2.me/submissions/3deb8b27-cb12-4ea0-b4cb-1a4e99d74594

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {s : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hs : s ∉ convexHull ℝ (Set.range z)) (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    s - carlsonAffineForm z u ≠ 0 := by
  intro h
  apply hs
  rw [sub_eq_zero.mp h]
  exact carlsonAffineForm_mem_convexHull z hu
end DirichletTransform
