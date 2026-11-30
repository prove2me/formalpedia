-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_eq_sum_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:48:39.101974+00:00
-- url     : https://prove2.me/submissions/637bf223-4147-4bb0-b2e4-3395c4b2eeb4

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued
public import Theorems.hex_50.hex_58.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t b z = ∑ i, b i * regCarlsonRSlit t (addDirichletUnit b i) z := by
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_regCarlsonRSlit t b) (fun w hw =>
      Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
        (analyticOnNhd_regCarlsonRSlit t (addDirichletUnit b i) w hw)) ?_ hz
  intro w hw
  change regCarlsonRSlit t b w = ∑ i, b i * regCarlsonRSlit t (addDirichletUnit b i) w
  simp_rw [regCarlsonRSlit_eq_continued t _ hw]
  exact regCarlsonRContinued_eq_sum_addDirichletUnit t b hw
end DirichletTransform
