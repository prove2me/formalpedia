-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_eq_integral_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:12:08.796044+00:00
-- url     : https://prove2.me/submissions/46ef10d2-ab57-4a56-b755-02a7ca5100bd

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Theorems.hex_0a.hex_62.Thm_DirichletTransform_isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull
public import Theorems.hex_9a.hex_33.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_integral


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regCarlsonRSlit t b z = regCarlsonRIntegral t b z :=
  (isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull t hz).eq_integral hb
end DirichletTransform
