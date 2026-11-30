-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:54:42.852544+00:00
-- url     : https://prove2.me/submissions/a85cc4f6-3896-4653-ab19-1b1914826c75

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued
public import Theorems.hex_f8.hex_c8.Thm_DirichletTransform_regCarlsonLContinued_eq_integral


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonLSlit t b z = regCarlsonLIntegral t b z := by
  rw [regCarlsonLSlit_eq_continued t b hz, regCarlsonLContinued_eq_integral t hz hb]
end DirichletTransform
