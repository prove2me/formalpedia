-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonLSlit_exponent_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:17.695713+00:00
-- url     : https://prove2.me/submissions/039c263b-0745-4ac2-a4d0-dcc2c47ea1c9

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_6b.hex_ae.Thm_DirichletTransform_analyticAt_regCarlsonLSlit_comp

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonLSlit (p none) (fun i => p (some i)) z) univ := by
  intro p _
  apply analyticAt_regCarlsonLSlit_comp _ _ analyticAt_const hz
  · exact (ContinuousLinearMap.proj none : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p
  · exact analyticAt_pi_iff.mpr fun i =>
      (ContinuousLinearMap.proj (some i) : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p
end DirichletTransform
