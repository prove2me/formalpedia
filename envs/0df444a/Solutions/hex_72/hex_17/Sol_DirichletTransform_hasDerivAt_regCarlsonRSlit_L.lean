-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRSlit_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:02.132697+00:00
-- url     : https://prove2.me/submissions/88437e9b-05bb-4b5f-8c0a-604da5a0ff18

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    HasDerivAt (fun s => regCarlsonRSlit s b z) (regCarlsonLSlit t b z) t :=
  (analyticAt_regCarlsonRSlit_comp analyticAt_id analyticAt_const analyticAt_const hz).differentiableAt.hasDerivAt
end DirichletTransform
