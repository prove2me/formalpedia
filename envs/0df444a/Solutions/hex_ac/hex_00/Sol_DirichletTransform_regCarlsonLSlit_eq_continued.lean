-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_eq_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:47:41.423539+00:00
-- url     : https://prove2.me/submissions/70cf6a3a-0f9b-4c42-b01d-3aa49467b6df

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLSlit t b z = regCarlsonLContinued t z hz b := by
  unfold regCarlsonLSlit regCarlsonLContinued
  simp_rw [regCarlsonRSlit_eq_continued _ b hz]
end DirichletTransform
