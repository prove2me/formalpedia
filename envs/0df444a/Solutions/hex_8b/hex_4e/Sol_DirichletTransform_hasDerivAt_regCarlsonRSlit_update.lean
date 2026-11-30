-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRSlit_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:13.736865+00:00
-- url     : https://prove2.me/submissions/45a71259-f4ac-4942-a2e6-418d2a329792

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Theorems.hex_b3.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRSlit
public import Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit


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
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    HasDerivAt (fun w => regCarlsonRSlit t b (Function.update z i w))
      (t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z) (z i) := by
  have h := ((analyticOnNhd_regCarlsonRSlit t b).analyticAt_update hz i).differentiableAt.hasDerivAt
  change HasDerivAt _ (carlsonPartialDeriv i (regCarlsonRSlit t b) z) (z i) at h
  rwa [carlsonPartialDeriv_regCarlsonRSlit t b hz i] at h
end DirichletTransform
