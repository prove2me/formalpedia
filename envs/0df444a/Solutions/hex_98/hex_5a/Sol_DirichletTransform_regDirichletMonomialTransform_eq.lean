-- Prove2me | solution 1 for DirichletTransform.regDirichletMonomialTransform_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:17:41.245675+00:00
-- url     : https://prove2.me/submissions/ad328ab3-beec-48b8-b13a-cf92c0accf27

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (m : ι → ℕ) (b : ι → ℂ) :
    regDirichletMonomialTransform m b =
      (∏ i, (ascPochhammer ℂ (m i)).eval (b i)) *
        (Gamma (∑ i, (b i + m i : ℂ)))⁻¹ := by
  rfl
end DirichletTransform
