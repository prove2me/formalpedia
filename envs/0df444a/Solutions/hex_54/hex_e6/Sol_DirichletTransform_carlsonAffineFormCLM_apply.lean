-- Prove2me | solution 1 for DirichletTransform.carlsonAffineFormCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:57.024382+00:00
-- url     : https://prove2.me/submissions/1d42e664-3088-42a8-9bca-32ca36bf93c4

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (u : ι → ℝ) (z : ι → ℂ) :
    carlsonAffineFormCLM u z = carlsonAffineForm z u := by
  simp [carlsonAffineFormCLM, carlsonAffineForm]
end DirichletTransform
