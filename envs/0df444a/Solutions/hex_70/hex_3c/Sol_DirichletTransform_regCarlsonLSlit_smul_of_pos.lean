-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_smul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:53:58.068899+00:00
-- url     : https://prove2.me/submissions/edfbe721-9383-4601-af5d-f7688f52b425

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
public import Theorems.hex_8a.hex_dd.Thm_DirichletTransform_carlsonRSlitDomain_smul_pos
public import Theorems.hex_6b.hex_ae.Thm_DirichletTransform_analyticAt_regCarlsonLSlit_comp
public import Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_7a.hex_25.Thm_DirichletTransform_regCarlsonLContinued_smul_of_pos
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued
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
    (hz : z ∈ carlsonRSlitDomain) {a : ℝ} (ha : 0 < a) :
    regCarlsonLSlit t b (fun i => (a : ℂ) * z i) =
      (a : ℂ) ^ t * (regCarlsonLSlit t b z + regCarlsonRSlit t b z * log (a : ℂ)) := by
  have hleft : AnalyticOnNhd ℂ (fun w : ι → ℂ => regCarlsonLSlit t b (fun i => (a : ℂ) * w i))
      carlsonRSlitDomain := by
    intro w hw
    apply analyticAt_regCarlsonLSlit_comp analyticAt_const analyticAt_const _
      (carlsonRSlitDomain_smul_pos hw ha)
    exact analyticAt_pi_iff.mpr fun i =>
      analyticAt_const.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w)
  have hright : AnalyticOnNhd ℂ (fun w : ι → ℂ =>
      (a : ℂ) ^ t * (regCarlsonLSlit t b w + regCarlsonRSlit t b w * log (a : ℂ)))
      carlsonRSlitDomain :=
    analyticOnNhd_const.mul ((analyticOnNhd_regCarlsonLSlit t b).add
      ((analyticOnNhd_regCarlsonRSlit t b).mul analyticOnNhd_const))
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane hleft hright ?_ hz
  intro w hw
  change regCarlsonLSlit t b (fun i => (a : ℂ) * w i) =
    (a : ℂ) ^ t * (regCarlsonLSlit t b w + regCarlsonRSlit t b w * log (a : ℂ))
  rw [regCarlsonLSlit_eq_continued t b (carlsonRVariableDomain_smul_pos hw ha),
    regCarlsonLSlit_eq_continued t b hw, regCarlsonRSlit_eq_continued t b hw]
  exact regCarlsonLContinued_smul_of_pos t b hw ha
end DirichletTransform
