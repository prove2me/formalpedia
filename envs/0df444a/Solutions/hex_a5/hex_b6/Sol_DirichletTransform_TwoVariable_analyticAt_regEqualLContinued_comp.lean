-- Prove2me | solution 1 for DirichletTransform.TwoVariable.analyticAt_regEqualLContinued_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:02:32.618704+00:00
-- url     : https://prove2.me/submissions/96dab3ea-1f95-443a-853c-08bcea8195de

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_ae.hex_84.Thm_DirichletTransform_TwoVariable_analyticOnNhd_regEqualLContinued_joint

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f b : E → ℂ} {p : E} {x y : ℂ} (hz : pair x y ∈ carlsonRVariableDomain)
    (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regEqualLContinued (f w) x y hz (b w)) p := by
  have hp : AnalyticAt ℂ (fun w => pair (f w) (b w)) p := by
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact hf
    · exact hb
  exact (analyticOnNhd_regEqualLContinued_joint x y hz (pair (f p) (b p)) trivial).comp_of_eq hp rfl
end DirichletTransform.TwoVariable
