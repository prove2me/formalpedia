-- Prove2me | solution 1 for AnalyticReference.An.H.pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:09.373783+00:00
-- url     : https://prove2.me/submissions/d0da90e7-bcaa-49e7-9550-ec53b96ec04c

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
private theorem pre_lemma {K : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (hK : DifferentiableAt ℂ K x) (v : Fin n → ℂ) :
    fderiv ℝ (fun t => (K t).re) x v = (fderiv ℂ K x v).re := by
  have h1 : HasFDerivAt (fun t => (K t).re) (Complex.reCLM.comp ((fderiv ℂ K x).restrictScalars ℝ)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hK.hasFDerivAt.restrictScalars ℝ)
  rw [h1.fderiv]
  rfl
private theorem pre_lemma_2 {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {c : E → E →L[𝕜] F} {x : E} (hc : DifferentiableAt 𝕜 c x) (u v : E) :
    fderiv 𝕜 (fun y => c y u) x v = fderiv 𝕜 c x v u := by
  rw [fderiv_clm_apply hc (differentiableAt_const u)]
  simp
end AnalyticReference.An.H
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution {G : (Fin n → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) : PshAt0 fun t => (G t).re := by
  have hc : ContDiffAt ℝ 2 (fun t => (G t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 (hG.contDiffAt.restrict_scalars ℝ)
  refine ⟨hc, fun w => ?_⟩
  have hev : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), AnalyticAt ℂ G t := hG.eventually_analyticAt
  have hψd : DifferentiableAt ℝ (fderiv ℝ (fun t => (G t).re)) 0 :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG' : AnalyticAt ℂ (fderiv ℂ G) 0 := hG.fderiv
  have key : ∀ v u : Fin n → ℂ,
      fderiv ℝ (fderiv ℝ (fun t => (G t).re)) 0 v u = (fderiv ℂ (fderiv ℂ G) 0 v u).re := by
    intro v u
    rw [← pre_lemma_2 hψd u v]
    have heq : (fun y => fderiv ℝ (fun t => (G t).re) y u) =ᶠ[𝓝 0] fun y => (fderiv ℂ G y u).re := by
      filter_upwards [hev] with y hy
      exact pre_lemma hy.differentiableAt u
    rw [heq.fderiv_eq]
    have hKu : DifferentiableAt ℂ (fun y => fderiv ℂ G y u) 0 :=
      hG'.differentiableAt.clm_apply (differentiableAt_const u)
    rw [pre_lemma hKu v, pre_lemma_2 hG'.differentiableAt u v]
  unfold levi
  rw [key, key]
  have hI : fderiv ℂ (fderiv ℂ G) 0 (Complex.I • w) (Complex.I • w) = - fderiv ℂ (fderiv ℂ G) 0 w w := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rw [hI, Complex.neg_re]
  simp
end AnalyticReference.An.H
