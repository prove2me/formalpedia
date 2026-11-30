-- Prove2me | solution 1 for DirichletTransform.TwoVariable.hasDerivAt_regEqualRContinued_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:35:18.924485+00:00
-- url     : https://prove2.me/submissions/f9fcc1e0-b776-455d-ad40-fd52d8cff7a0

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_a7.hex_f6.Thm_DirichletTransform_TwoVariable_analyticAt_regEqualRContinued_comp


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regEqualRContinued s x y hz β)
      (regEqualLContinued t x y hz β) t :=
  (analyticAt_regEqualRContinued_comp hz analyticAt_id analyticAt_const).differentiableAt.hasDerivAt
end DirichletTransform.TwoVariable
