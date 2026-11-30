-- Prove2me | solution 1 for DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:35.563626+00:00
-- url     : https://prove2.me/submissions/14e7916c-9859-4ea3-b93b-69c57019fae4

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Theorems.hex_b3.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRSlit
public import Theorems.hex_95.hex_d2.Thm_DirichletTransform_regCarlsonRSlit_eq_sum_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonRSlit t b) z = t * regCarlsonRSlit (t - 1) b z := by
  simp_rw [carlsonPartialDeriv_regCarlsonRSlit t b hz, mul_assoc]
  rw [← Finset.mul_sum, ← regCarlsonRSlit_eq_sum_addDirichletUnit (t - 1) b hz]
end DirichletTransform
