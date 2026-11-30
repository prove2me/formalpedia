-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_carlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:24:20.400639+00:00
-- url     : https://prove2.me/submissions/8ebb2b67-0660-406d-b13f-e4dc5880b20c

module
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Definitions.hex_09.hex_4c.Def_Carlson_R_EulerPoisson
public import Theorems.hex_8a.hex_dc.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonRSlit
public import Theorems.hex_4a.hex_3e.Thm_DirichletTransform_carlsonEulerPoissonOperator_const_mul


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (carlsonRSlit t b) = 0 := by
  change carlsonEulerPoissonOperator i j b z
    (fun w => Gamma (∑ k, b k) * regCarlsonRSlit t b w) = 0
  rw [carlsonEulerPoissonOperator_const_mul,
    carlsonEulerPoissonOperator_regCarlsonRSlit t b hz i j, mul_zero]
end DirichletTransform
