-- Prove2me | solution 1 for AnalyticReference.An.H.ptouch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:28:43.175842+00:00
-- url     : https://prove2.me/submissions/eaafa945-9838-4aaf-ac82-0888da03266f

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_e7.hex_f9.Thm_AnalyticReference_An_H_snd_nonneg
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
private theorem padd_lemma {f g : (Fin n → ℂ) → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    fderiv ℝ (fderiv ℝ (fun t => f t + g t)) 0 = fderiv ℝ (fderiv ℝ f) 0 + fderiv ℝ (fderiv ℝ g) 0 := by
  have ef : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have eg : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have hEq : fderiv ℝ (fun t => f t + g t) =ᶠ[𝓝 0] fun t => fderiv ℝ f t + fderiv ℝ g t := by
    filter_upwards [ef, eg] with t h1 h2
    exact fderiv_fun_add h1 h2
  rw [hEq.fderiv_eq]
  exact fderiv_fun_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
end AnalyticReference.An.H
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution (hf : ContDiffAt ℝ 2 f 0) (hg : PshAt0 g) (h0 : g 0 = f 0) (h : ∀ᶠ t in 𝓝 0, g t ≤ f t) :
    PshAt0 f := by
  have hfg : ContDiffAt ℝ 2 (fun t => f t - g t) 0 := hf.sub hg.1
  have hmin : IsLocalMin (fun t => f t - g t) 0 := by
    filter_upwards [h] with t ht
    show f 0 - g 0 ≤ f t - g t
    rw [h0]
    linarith
  have hsum : (fun t => (f t - g t) + g t) = f := by
    funext t
    ring
  refine ⟨hf, fun w => ?_⟩
  have e := padd_lemma hfg hg.1
  beta_reduce at e
  rw [hsum] at e
  have e2 : levi f 0 w = (fderiv ℝ (fderiv ℝ (fun t => f t - g t)) 0 w w
      + fderiv ℝ (fderiv ℝ (fun t => f t - g t)) 0 (Complex.I • w) (Complex.I • w)) / 4 + levi g 0 w := by
    unfold levi
    rw [e]
    simp only [ContinuousLinearMap.add_apply]
    ring
  rw [e2]
  have a1 := snd_nonneg hfg hmin w
  have a2 := snd_nonneg hfg hmin (Complex.I • w)
  have a3 := hg.2 w
  linarith
end AnalyticReference.An.H
