-- Prove2me | solution 1 for DirichletTransform.carlsonRUnitIntervalIntegral_eq_gamma_mul_slit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:29:48.47241+00:00
-- url     : https://prove2.me/submissions/306e0cc5-26f4-4d60-ad02-eb9598b696de

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued
public import Theorems.hex_82.hex_3b.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_slit
public import Theorems.hex_ae.hex_47.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_continued


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a a' : ℂ} {b z : ι → ℂ} (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRSlitDomain) :
    carlsonRUnitIntervalIntegral a a' b z =
      (Gamma a * Gamma a') * regCarlsonRSlit (-a) b z := by
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_carlsonRUnitIntervalIntegral_slit a a' b ha ha')
    (fun z hz => analyticAt_const.mul (analyticOnNhd_regCarlsonRSlit (-a) b z hz)) ?_ hz
  intro w hw
  change carlsonRUnitIntervalIntegral a a' b w =
    (Gamma a * Gamma a') * regCarlsonRSlit (-a) b w
  rw [regCarlsonRSlit_eq_continued (-a) b hw]
  exact carlsonRUnitIntervalIntegral_eq_gamma_mul_continued ha ha' hsum hw
end DirichletTransform
