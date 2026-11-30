-- Prove2me | solution 1 for GlobalTheory.LeviGradCoord.grad_sq_mul_eq_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:59.907277+00:00
-- url     : https://prove2.me/submissions/dc1befbf-b615-4459-9067-75563f6213f0

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentity
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_LeviLogChain_levi_add_of
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_LeviLogChain_levi_const_mul_of
import Theorems.hex_f0.hex_31.Thm_GlobalTheory_LeviLogChain_levi_log
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_Mean4O_BdSec_contDiffAt_log_norm
import Theorems.hex_31.hex_b4.Thm_GlobalTheory_Mean4O_BdSec_levi_log_norm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0c.hex_a1.Thm_ReciprocityTheory_AnForm_M_two_le_infty
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviGradCoord
namespace GlobalTheory.LeviGradCoord
theorem _root_.solution : ∀ {e : ℕ} (h : (Fin e → ℂ) → ℂ) (Φ N : (Fin e → ℂ) → ℝ) (z w : Fin e → ℂ),
    AnalyticAt ℂ h z → h z ≠ 0 → ContDiffAt ℝ 2 Φ z →
    N =ᶠ[nhds z] (fun y => ‖h y‖ ^ 2 * Real.exp (-2 * Φ y)) →
    ((fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z w) ^ 2 +
      (fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z (Complex.I • w)) ^ 2) / 4 * N z =
      levi N z w + 2 * N z * levi Φ z w := by
  intro e h Φ N z w hh h0 hΦ hN
  have hL : ContDiffAt ℝ 2 (fun y => Real.log ‖h y‖) z :=
    (GlobalTheory.Mean4O.BdSec.contDiffAt_log_norm hh h0).of_le two_le_infty
  have hL2 : ContDiffAt ℝ 2 (fun y => 2 * Real.log ‖h y‖) z := contDiffAt_const.mul hL
  have hΦ2 : ContDiffAt ℝ 2 (fun y => (-2) * Φ y) z := contDiffAt_const.mul hΦ
  have hFc : ContDiffAt ℝ 2 (fun y => 2 * Real.log ‖h y‖ + (-2) * Φ y) z := hL2.add hΦ2
  have hne : ∀ᶠ y in 𝓝 z, h y ≠ 0 := hh.continuousAt.eventually_ne h0
  have hNF : N =ᶠ[𝓝 z] fun y => Real.exp (2 * Real.log ‖h y‖ + (-2) * Φ y) := by
    filter_upwards [hN, hne] with y hy hy0
    have hp : (0 : ℝ) < ‖h y‖ := norm_pos_iff.2 hy0
    have h2 : Real.exp (2 * Real.log ‖h y‖) = ‖h y‖ ^ 2 := by
      rw [show (2 : ℝ) * Real.log ‖h y‖ = Real.log (‖h y‖ ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [hy, Real.exp_add, h2]
  have hNc : ContDiffAt ℝ 2 N z :=
    (Real.contDiff_exp.contDiffAt.comp z hFc).congr_of_eventuallyEq hNF
  have hpos : 0 < N z := by rw [hNF.eq_of_nhds]; exact Real.exp_pos _
  have hlogF : (fun y => Real.log (N y)) =ᶠ[𝓝 z] fun y => 2 * Real.log ‖h y‖ + (-2) * Φ y :=
    hNF.mono fun y hy => by simp only at hy ⊢; rw [hy, Real.log_exp]
  have hlevi : levi (fun y => Real.log (N y)) z w = -2 * levi Φ z w := by
    rw [ReciprocityTheory.AnForm.levi_congr hlogF w, GlobalTheory.LeviLogChain.levi_add_of hL2 hΦ2 w,
      GlobalTheory.LeviLogChain.levi_const_mul_of _ hL w, GlobalTheory.LeviLogChain.levi_const_mul_of _ hΦ w,
      GlobalTheory.Mean4O.BdSec.levi_log_norm hh h0 w]
    ring
  have hchain := GlobalTheory.LeviLogChain.levi_log hNc hpos w
  rw [hlevi] at hchain
  have hD : HasFDerivAt (fun y => Real.exp 1 - Real.log (N y)) (-((N z)⁻¹ • fderiv ℝ N z)) z :=
    ((hNc.differentiableAt (by norm_num)).hasFDerivAt.log hpos.ne').const_sub (Real.exp 1)
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hN0 : N z ≠ 0 := hpos.ne'
  field_simp at hchain ⊢
  linear_combination hchain
end GlobalTheory.LeviGradCoord
