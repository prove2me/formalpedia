-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_eq_partialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:24.218938+00:00
-- url     : https://prove2.me/submissions/952915bc-0e07-43d3-9118-63d84f91811d

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (G : (ι → ℂ) → ℂ) :
    carlsonPartialDeriv i G = SeveralComplexVariables.partialDeriv i G := rfl
end DirichletTransform
