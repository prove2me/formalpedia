-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:47:47.398134+00:00
-- url     : https://prove2.me/submissions/f08322d7-4eaf-4d3b-b4ed-05a067663b5d

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral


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
    regCarlsonRSlit t b z = regCarlsonRIntegral t b z := by
  rw [regCarlsonRSlit_eq_continued t b hz, regCarlsonRContinued_eq_integral t hz hb]
end DirichletTransform
