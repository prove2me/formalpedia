-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonLContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:09.965383+00:00
-- url     : https://prove2.me/submissions/ba67584a-3eb8-4a50-9b70-625c1b88e478

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_88.hex_46.Thm_DirichletTransform_analyticAt_regCarlsonLContinued_comp

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regCarlsonLContinued t z hz) Set.univ :=
  fun _ _ => analyticAt_regCarlsonLContinued_comp hz analyticAt_const analyticAt_id
end DirichletTransform
