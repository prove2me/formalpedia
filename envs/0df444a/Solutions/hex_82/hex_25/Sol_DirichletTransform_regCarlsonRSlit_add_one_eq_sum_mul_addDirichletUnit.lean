-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:01.985022+00:00
-- url     : https://prove2.me/submissions/dcf0f45e-0658-4ed2-8ec0-db6d9c32b0ae

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued
public import Theorems.hex_1e.hex_f9.Thm_DirichletTransform_regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit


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
    regCarlsonRSlit (t + 1) b z =
      ∑ i, b i * z i * regCarlsonRSlit t (addDirichletUnit b i) z := by
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_regCarlsonRSlit (t + 1) b) (fun w hw =>
      Finset.analyticAt_fun_sum _ fun i _ =>
        (analyticAt_const.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w)).mul
          (analyticOnNhd_regCarlsonRSlit t (addDirichletUnit b i) w hw)) ?_ hz
  intro w hw
  change regCarlsonRSlit (t + 1) b w =
    ∑ i, b i * w i * regCarlsonRSlit t (addDirichletUnit b i) w
  simp_rw [regCarlsonRSlit_eq_continued _ _ hw]
  exact regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit t b hw
end DirichletTransform
