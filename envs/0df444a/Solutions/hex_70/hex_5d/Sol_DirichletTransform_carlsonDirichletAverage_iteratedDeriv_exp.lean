-- Prove2me | solution 1 for DirichletTransform.carlsonDirichletAverage_iteratedDeriv_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:27:50.437377+00:00
-- url     : https://prove2.me/submissions/bb3a9d5f-3831-4df7-b084-72a61f3c8e23

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Theorems.hex_fb.hex_d7.Thm_DirichletTransform_regCarlsonDirichletAverage_iteratedDeriv_exp

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (n : ℕ) (b z : ι → ℂ) :
    Gamma (∑ i, b i) *
        regCarlsonDirichletAverage b z (iteratedDeriv n exp) =
      carlsonSIntegral b z := by
  rw [regCarlsonDirichletAverage_iteratedDeriv_exp]
  rfl
end DirichletTransform
