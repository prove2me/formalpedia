-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_three_node
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:48:41.124395+00:00
-- url     : https://prove2.me/submissions/cbf5b249-1cf8-484f-adc1-3322f03ed3f0

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_40.hex_7c.Thm_DirichletTransform_regCarlsonLContinued_three_node
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j k : ι) :
    (z i - z j) * regCarlsonLSlit t (b - Pi.single k 1) z +
      (z j - z k) * regCarlsonLSlit t (b - Pi.single i 1) z +
      (z k - z i) * regCarlsonLSlit t (b - Pi.single j 1) z = 0 := by
  have hterm (i j k : ι) : AnalyticOnNhd ℂ
      (fun w => (w i - w j) * regCarlsonLSlit t (b - Pi.single k 1) w) carlsonRSlitDomain := by
    intro w hw
    exact (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w).sub
      ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt w)).mul
        (analyticOnNhd_regCarlsonLSlit t _ w hw)
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (((hterm i j k).add (hterm j k i)).add (hterm k i j)) analyticOnNhd_const ?_ hz
  intro w hw
  change (w i - w j) * regCarlsonLSlit t (b - Pi.single k 1) w +
    (w j - w k) * regCarlsonLSlit t (b - Pi.single i 1) w +
    (w k - w i) * regCarlsonLSlit t (b - Pi.single j 1) w = 0
  simp_rw [regCarlsonLSlit_eq_continued _ _ hw]
  exact regCarlsonLContinued_three_node t b hw i j k
end DirichletTransform
