-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonSIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:23:35.997137+00:00
-- url     : https://prove2.me/submissions/e3d43a20-d74c-47ad-8f3d-c1aecce9bd5f

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Theorems.hex_9b.hex_a1.Thm_DirichletTransform_hasDerivAt_regCarlsonSIntegral_update
public import Theorems.hex_92.hex_05.Thm_DirichletTransform_mul_regDirichletIntegral_addDirichletUnit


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
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (i : ι) :
    carlsonPartialDeriv i (regCarlsonSIntegral b) z =
      b i * regCarlsonSIntegral (addDirichletUnit b i) z := by
  rw [carlsonPartialDeriv, (hasDerivAt_regCarlsonSIntegral_update hb i).deriv]
  exact (mul_regDirichletIntegral_addDirichletUnit hb i
    (fun u ↦ exp (carlsonAffineForm z u))).symm
end DirichletTransform
