-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:44.153443+00:00
-- url     : https://prove2.me/submissions/7b94437f-35d2-4324-aa09-36f2ad909c92

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Theorems.hex_92.hex_a5.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (carlsonRIntegral t b) carlsonRVariableDomain := by
  intro z hz
  exact analyticAt_const.mul (analyticOnNhd_regCarlsonRIntegral t hb z hz)
end DirichletTransform
