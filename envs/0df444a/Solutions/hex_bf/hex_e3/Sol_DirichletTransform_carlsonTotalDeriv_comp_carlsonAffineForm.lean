-- Prove2me | solution 1 for DirichletTransform.carlsonTotalDeriv_comp_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:12.030391+00:00
-- url     : https://prove2.me/submissions/c58e5183-b8b6-4b22-a5fb-4ce0cf901180

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Theorems.hex_b1.hex_0d.Thm_DirichletTransform_carlsonPartialDeriv_comp_carlsonAffineForm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {f : ℂ → ℂ} {f' : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonTotalDeriv (fun z => f (carlsonAffineForm z u)) z = f' := by
  simp_rw [carlsonTotalDeriv, carlsonPartialDeriv_comp_carlsonAffineForm _ hf,
    ← Finset.sum_mul]
  have hsum : ∑ i, (u i : ℂ) = 1 := by exact_mod_cast hu.2
  rw [hsum, one_mul]
end DirichletTransform
