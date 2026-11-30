-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:34.404754+00:00
-- url     : https://prove2.me/submissions/532539e6-d7de-4cef-bc1f-df42f8e6d9fd

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
public import Theorems.hex_c1.hex_e5.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_regCarlsonLSlit
public import Theorems.hex_84.hex_59.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_isRegCarlsonContinuation


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ)
    {z : ι → ℂ} (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    IsRegCarlsonContinuation (carlsonLKernel t) z (fun b => regCarlsonLSlit t b z) :=
  (isJointRegCarlsonContinuationOn_regCarlsonLSlit t).isRegCarlsonContinuation hz
end DirichletTransform
