-- Prove2me | solution 1 for AnalyticReference.An.H.psh_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:07.903436+00:00
-- url     : https://prove2.me/submissions/16c595cd-e44e-4cf7-891a-64ca21532701

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Theorems.hex_14.hex_51.Thm_AnalyticReference_An_H_posDef_ofReal
import Theorems.hex_54.hex_a1.Thm_AnalyticReference_An_H_analyticAt_det
import Theorems.hex_f4.hex_21.Thm_AnalyticReference_An_H_padd
import Theorems.hex_55.hex_fc.Thm_AnalyticReference_An_H_plog_norm
import Theorems.hex_8e.hex_b7.Thm_AnalyticReference_An_H_pre
import Theorems.hex_85.hex_cf.Thm_AnalyticReference_An_H_ptouch
import Theorems.hex_9f.hex_5b.Thm_AnalyticReference_An_det_eq_re
import Theorems.hex_a1.hex_d5.Thm_AnalyticReference_An_det_re_pos
import Theorems.hex_f4.hex_fb.Thm_AnalyticReference_An_logdet_dual_ge
import Theorems.hex_b3.hex_5f.Thm_AnalyticReference_An_logdet_le
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open ReciprocityTheory.AnForm Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
variable {n k r : ℕ}
namespace AnalyticReference.An.H
theorem _root_.solution {τ : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ} {V : (Fin n → ℂ) → Matrix (Fin r) (Fin k) ℂ}
    {f : (Fin n → ℂ) → ℝ} (d : ℝ) (hτ : ∀ p q, AnalyticAt ℂ (fun u => τ u p q) 0)
    (hV : ∀ p q, AnalyticAt ℂ (fun u => V u p q) 0) (hV0 : Function.Injective (V 0).vecMul)
    (hpos : ∀ᶠ u in 𝓝 0, ((τ u).map Complex.im).PosDef) (hf : ContDiffAt ℝ 2 f 0)
    (he : ∀ᶠ u in 𝓝 0, (V u * (((τ u).map Complex.im).map Complex.ofReal)⁻¹ * (V u)ᴴ).PosDef →
      f u = d + Real.log (V u * (((τ u).map Complex.im).map Complex.ofReal)⁻¹ * (V u)ᴴ).det.re) : PshAt0 f := by
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ,
      ∀ u, Y u = ((τ u).map Complex.im).map Complex.ofReal := ⟨_, fun _ => rfl⟩
  simp only [← hY] at he
  have hYp : ∀ᶠ u in 𝓝 0, (Y u).PosDef := hpos.mono fun u hu => by rw [hY]; exact posDef_ofReal hu
  have hY0 := hYp.self_of_nhds
  have huY : IsUnit (Y 0).det := IsUnit.mk0 _ hY0.det_pos.ne'
  obtain ⟨C, hC⟩ : ∃ C, C = (Y 0)⁻¹ * (V 0)ᴴ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = V 0 * (Y 0)⁻¹ * (V 0)ᴴ := ⟨_, rfl⟩
  have hGp : G.PosDef := by rw [hG]; exact hY0.inv.mul_mul_conjTranspose_same hV0
  have huG : IsUnit G.det := IsUnit.mk0 _ hGp.det_pos.ne'
  have hVC : V 0 * C = G := by rw [hC, hG, Matrix.mul_assoc]
  have hM0 : Cᴴ * Y 0 * C = G := by
    rw [hC, hG, conjTranspose_mul, conjTranspose_conjTranspose, hY0.inv.1.eq]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ huY]
  have hCi : Function.Injective C.mulVec := by
    have h1 : Function.Injective G.mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 huG)
    intro x y hxy
    apply h1
    rw [← hVC, ← mulVec_mulVec, ← mulVec_mulVec, hxy]
  have hF : AnalyticAt ℂ (fun u => (V u * C).det) 0 := analyticAt_det fun p q => by
    simp only [mul_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ => (hV _ _).mul analyticAt_const
  have hF0 : (V 0 * C).det ≠ 0 := by rw [hVC]; exact huG.ne_zero
  obtain ⟨Km, hK⟩ : ∃ Km, Km = C * G⁻¹ * Cᴴ := ⟨_, rfl⟩
  have hT : AnalyticAt ℂ (fun u => ∑ p, ∑ q, ((Km p q).re : ℂ) * (Complex.I * τ u q p)) 0 :=
    Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q _ =>
      analyticAt_const.mul (analyticAt_const.mul (hτ _ _))
  have htr : ∀ u, (∑ p, ∑ q, ((Km p q).re : ℂ) * (Complex.I * τ u q p)).re = -(G⁻¹ * (Cᴴ * Y u * C)).trace.re := by
    intro u
    have e : (G⁻¹ * (Cᴴ * Y u * C)).trace = (Km * Y u).trace := by
      rw [hK, ← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, hY]
    simp [trace, mul_apply, Complex.re_sum]
  have hg := padd (plog_norm 2 (d - Real.log G.det.re + r) hF hF0) (pre hT)
  refine ptouch hf hg ?_ ?_
  · rw [he.self_of_nhds (hG ▸ hGp), htr, hM0, hVC, ← hG, nonsing_inv_mul _ huG, trace_one]
    have : ‖G.det‖ = G.det.re := by
      rw [det_eq_re hGp, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (det_re_pos hGp).le]
    rw [this]
    simp
    ring
  · filter_upwards [he, hYp, hF.continuousAt.eventually_ne hF0] with u h1 h2 h3
    have hN : Cᴴ * (V u)ᴴ = (V u * C)ᴴ := (conjTranspose_mul _ _).symm
    have hVi : Function.Injective (V u).vecMul := by
      have h4 : Function.Injective (V u * C).vecMul :=
        Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ h3))
      intro x y hxy
      apply h4
      have hxy' : x ᵥ* V u = y ᵥ* V u := hxy
      show x ᵥ* (V u * C) = y ᵥ* (V u * C)
      rw [← vecMul_vecMul, ← vecMul_vecMul, hxy']
    have hGu := h2.inv.mul_mul_conjTranspose_same hVi
    have hM := h2.conjTranspose_mul_mul_same hCi
    have a1 := logdet_dual_ge h2 (V u)ᴴ C hM (by rwa [conjTranspose_conjTranspose])
      (by rw [hN, det_conjTranspose]; exact star_ne_zero.2 h3)
    rw [hN, det_conjTranspose, norm_star, conjTranspose_conjTranspose] at a1
    have a2 := logdet_le hM hGp
    rw [h1 hGu, htr]
    linarith
end AnalyticReference.An.H
