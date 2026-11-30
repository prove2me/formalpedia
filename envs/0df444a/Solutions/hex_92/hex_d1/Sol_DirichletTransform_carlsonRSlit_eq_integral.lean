-- Prove2me | solution 1 for DirichletTransform.carlsonRSlit_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:08:16.276353+00:00
-- url     : https://prove2.me/submissions/cead91b3-1075-4b65-ad64-5a5d645c9b0c

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_95.hex_fc.Thm_DirichletTransform_regCarlsonRSlit_eq_integral

set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRSlit t b z = carlsonRIntegral t b z := by
  rw [carlsonRSlit, carlsonRIntegral, regCarlsonRSlit_eq_integral t hb hz]
end DirichletTransform
