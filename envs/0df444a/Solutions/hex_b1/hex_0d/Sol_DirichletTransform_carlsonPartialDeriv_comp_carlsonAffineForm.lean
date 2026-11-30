-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_comp_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:45.256351+00:00
-- url     : https://prove2.me/submissions/ee22d3cb-17bd-4a4e-9f2f-b95c5930d76d

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Theorems.hex_c3.hex_52.Thm_DirichletTransform_HasDerivAt_comp_carlsonAffineForm_update

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {f : ℂ → ℂ} {f' : ℂ}
    {z : ι → ℂ} {u : ι → ℝ} (i : ι)
    (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonPartialDeriv i (fun z ↦ f (carlsonAffineForm z u)) z = (u i : ℂ) * f' := by
  unfold carlsonPartialDeriv
  exact (HasDerivAt.comp_carlsonAffineForm_update i hf).deriv
end DirichletTransform
