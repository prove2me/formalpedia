-- Prove2me | solution 1 for DirichletTransform.carlsonLSlit_eq_integral_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:47:56.685748+00:00
-- url     : https://prove2.me/submissions/cc3b0ffe-8de0-4755-9da9-9084091dcffb

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
public import Theorems.hex_c6.hex_fd.Thm_DirichletTransform_regCarlsonLSlit_eq_integral_of_convexHull

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    carlsonLSlit t b z = carlsonLIntegral t b z := by
  rw [carlsonLSlit, carlsonLIntegral, regCarlsonLSlit_eq_integral_of_convexHull t hb hz]
end DirichletTransform
