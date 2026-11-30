-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRContinued_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:17.618129+00:00
-- url     : https://prove2.me/submissions/ce0a89a1-c2ac-4572-82fe-993f70356213

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_c8.hex_68.Thm_DirichletTransform_analyticAt_regCarlsonRContinued_comp


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regCarlsonRContinued s z hz b)
      (regCarlsonLContinued t z hz b) t :=
  (analyticAt_regCarlsonRContinued_comp hz analyticAt_id analyticAt_const).differentiableAt.hasDerivAt
end DirichletTransform
