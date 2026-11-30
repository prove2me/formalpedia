-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_regCarlsonLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:56:52.814874+00:00
-- url     : https://prove2.me/submissions/65b03d6f-6a59-4307-81ab-77ed515e8a55

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_d2.hex_ba.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonDirichletAverage
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (regCarlsonLIntegral t b) = 0 :=
  carlsonEulerPoissonOperator_regCarlsonDirichletAverage
    isOpen_carlsonRightHalfPlane convex_carlsonRightHalfPlane
    ((analyticOnNhd_carlsonLKernel t).mono carlsonRightHalfPlane_subset_slitPlane)
    hb (Set.range_subset_iff.mpr hz) i j
end DirichletTransform
