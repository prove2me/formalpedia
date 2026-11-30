-- Prove2me | solution 1 for AnalyticReference.An.H.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:44.085916+00:00
-- url     : https://prove2.me/submissions/7de2164d-801e-4a7e-8abb-771228e8f59b

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_8b.hex_77.Thm_AnalyticReference_An_H_one_le_logR
import Theorems.hex_b5.hex_f7.Thm_AnalyticReference_An_H_tame_of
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



set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution (hf : Tame a f) (hg : Tame a g) : Tame a fun t => f t + g t := by
  obtain ⟨ε₁, C₁, hε₁, -, hC₁, hf⟩ := hf
  obtain ⟨ε₂, C₂, hε₂, -, hC₂, hg⟩ := hg
  apply tame_of (ε := min ε₁ ε₂) (C₁ := C₁ + C₂) (C₂ := C₁ + C₂) (e := C₁ + C₂) (lt_min hε₁ hε₂) (by linarith) (by linarith) (by linarith)
  intro t ht ht1 hoff
  beta_reduce
  obtain ⟨hfc, hf1, hf2⟩ := hf t (lt_of_lt_of_le ht (min_le_left _ _)) hoff
  obtain ⟨hgc, hg1, hg2⟩ := hg t (lt_of_lt_of_le ht (min_le_right _ _)) hoff
  have hL := one_le_logR ht1 hoff
  have hE := (Real.exp_pos (logR a t / 2)).le
  have p1 : logR a t ^ C₁ ≤ logR a t ^ (C₁ + C₂) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have p2 : logR a t ^ C₂ ≤ logR a t ^ (C₁ + C₂) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hfc.add hgc, ?_, ?_⟩
  · calc |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
      _ ≤ _ := by linarith
  · rw [fderiv_fun_add (hfc.differentiableAt hn) (hgc.differentiableAt hn)]
    calc ‖fderiv ℝ f t + fderiv ℝ g t‖ ≤ ‖fderiv ℝ f t‖ + ‖fderiv ℝ g t‖ := norm_add_le _ _
      _ ≤ C₁ * logR a t ^ C₁ * Real.exp (logR a t / 2) + C₂ * logR a t ^ C₂ * Real.exp (logR a t / 2) := add_le_add hf2 hg2
      _ ≤ (C₁ + C₂) * logR a t ^ (C₁ + C₂) * Real.exp (logR a t / 2) := by
        have a1 : C₁ * logR a t ^ C₁ ≤ C₁ * logR a t ^ (C₁ + C₂) := mul_le_mul_of_nonneg_left p1 hC₁
        have a2 : C₂ * logR a t ^ C₂ ≤ C₂ * logR a t ^ (C₁ + C₂) := mul_le_mul_of_nonneg_left p2 hC₂
        nlinarith
end AnalyticReference.An.H
