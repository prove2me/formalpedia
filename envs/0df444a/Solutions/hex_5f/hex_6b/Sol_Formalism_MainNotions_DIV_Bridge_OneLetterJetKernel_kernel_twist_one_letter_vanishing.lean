-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.kernel_twist_one_letter_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:12:49.878417+00:00
-- url     : https://prove2.me/submissions/9bb6449e-187c-4d82-b7fd-75f8c836850b

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog
import Theorems.hex_ba.hex_5b.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_jetLogG
import Theorems.hex_f9.hex_7a.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_CX
import Theorems.hex_04.hex_6d.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_pr
import Theorems.hex_3a.hex_ac.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_integral_subst_pr
import Theorems.hex_b7.hex_c6.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_subst_pr_jetLogG
import Theorems.hex_4e.hex_c4.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_constant_coeff_zero_of_vanishing_alt
import Theorems.hex_a9.hex_c2.Thm_Formalism_DworkPowerSeriesWeights_OneGauss_cc_expo
import Theorems.hex_65.hex_7a.Thm_Formalism_DworkPowerSeriesWeights_OneGauss_subst_expo
import Theorems.hex_54.hex_79.Thm_Formalism_DworkPowerSeriesWeights_OneGauss_thetaOne_eq
import Theorems.hex_df.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_generalized_log_inverse
import Theorems.hex_58.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_logarithm_weight_comparison
import Theorems.hex_df.hex_93.Thm_Formalism_DworkPowerSeriesWeights_subst_mvExp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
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
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution : KernelTwistOneLetterVanishing := by
  intro L ep0 be hep0 h3 hB0
  classical
  obtain ⟨ep, hep, sg, hsg, U, hU, hTh⟩ := hB0
  have hbe := constant_coeff_zero_of_vanishing_alt L.l 2 h3
  obtain ⟨G, hG0, hG, -⟩ := generalized_log_inverse.{0, 0} ℂ_[L.l] L.l (Fact.out)
    (ZV 1 L.N0 L.N1) (fun y => (y.1 - 2, y.2.1, y.2.2))
  have hent := (logarithm_weight_comparison.{0} ℂ_[L.l] L.l 1 L.N0 L.N1).2.1
  have hG' : ∀ y, MvPowerSeries.subst G (Formalism.BasicNotions.jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1) y) = MvPowerSeries.X y :=
    fun y => by rw [jetLogG_eq_entLog, hent]; exact hG y
  have hGs : MvPowerSeries.HasSubst G := MvPowerSeries.hasSubst_of_constantCoeff_zero hG0
  have hlg := hasSubst_jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1)
  have hπ := hasSubst_pr L.N0 L.N1 (K := ℂ_[L.l])
  set Pπ := (fun w : V1 L.N0 L.N1 => (MvPowerSeries.X w.2 : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])) with hPπ
  set Ψ := MvPowerSeries.subst (fun v : V1 L.N0 L.N1 =>
    MvPowerSeries.C ep0 * (MvPowerSeries.X v : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l])) L.Th with hΨ
  have h1 : L.Tht ep0 = MvPowerSeries.subst (Formalism.BasicNotions.jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1)) Ψ := by
    unfold product_zeroth_first_parts.Loc1.Tht
    rw [hΨ, MvPowerSeries.subst_comp_subst_apply (hasSubst_CX ep0) hlg]
    congr 1
    funext v
    rw [MvPowerSeries.subst_mul hlg, MvPowerSeries.subst_C, MvPowerSeries.subst_X hlg]
  have hinv : ∀ F : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l],
      MvPowerSeries.subst G (MvPowerSeries.subst (Formalism.BasicNotions.jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1)) F) = F := by
    intro F
    rw [MvPowerSeries.subst_comp_subst_apply hlg hGs]
    have : (fun v => MvPowerSeries.subst G (Formalism.BasicNotions.jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1) v)) =
        (MvPowerSeries.X : V1 L.N0 L.N1 → MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l]) := funext hG'
    rw [this, MvPowerSeries.subst_self]
    rfl
  have h2 := congrArg (MvPowerSeries.subst G) (h1.symm.trans hTh)
  rw [hinv, MvPowerSeries.subst_mul hGs, hinv] at h2

  set g : Fin L.N0 × Fin L.N1 → MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l] :=
    fun x => MvPowerSeries.subst Pπ (G (0, x)) with hgdef
  have hg0 : ∀ y, MvPowerSeries.constantCoeff (g y) = 0 := fun y =>
    MvPowerSeries.constantCoeff_subst_eq_zero hπ (fun w => MvPowerSeries.constantCoeff_X _) (hG0 _)
  have hgs : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hgπ : (fun w : V1 L.N0 L.N1 => MvPowerSeries.subst g (Pπ w)) =
      fun w => MvPowerSeries.subst Pπ (G w) := by
    funext w
    have hw : ((0 : ZMod 1), w.2) = w := Prod.ext (Subsingleton.elim _ _) rfl
    show MvPowerSeries.subst g (MvPowerSeries.X w.2) = _
    rw [MvPowerSeries.subst_X hgs, hgdef]
    show MvPowerSeries.subst Pπ (G (0, w.2)) = _
    rw [hw]
  have hcomp : ∀ F : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l],
      MvPowerSeries.subst g (MvPowerSeries.subst Pπ F) = MvPowerSeries.subst Pπ (MvPowerSeries.subst G F) := by
    intro F
    rw [MvPowerSeries.subst_comp_subst_apply hπ hgs, MvPowerSeries.subst_comp_subst_apply hGs hπ, hgπ]
  refine ⟨g, MvPowerSeries.subst Pπ U, sg, ep, hep, hg0, ?_, integral_subst_pr L.N0 L.N1 hU, hsg, ?_⟩
  · intro x
    rw [← subst_pr_jetLogG L.l L.N0 L.N1 (0, x), hcomp, hG', MvPowerSeries.subst_X hπ]
  · have hL : MvPowerSeries.subst (fun v : ZMod 1 × Fin L.N0 × Fin L.N1 =>
        MvPowerSeries.C ep0 * (MvPowerSeries.X v.2 : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])) L.Th =
        MvPowerSeries.subst Pπ Ψ := by
      rw [hΨ, MvPowerSeries.subst_comp_subst_apply (hasSubst_CX ep0) hπ]
      congr 1
      funext v
      rw [MvPowerSeries.subst_mul hπ, MvPowerSeries.subst_C, MvPowerSeries.subst_X hπ]
    rw [hL, h2, MvPowerSeries.subst_mul hπ, OneGauss.thetaOne_eq, hcomp]
    congr 1
    have hE : ∀ a b, (MvPowerSeries.subst (fun s : ZMod 2 => if s = 0 then
          (MvPowerSeries.X (0, a, b) : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l])
        else MvPowerSeries.C ep * MvPowerSeries.X (0, a, b)) be) =
        MvPowerSeries.subst (fun s : ZMod 2 => (if s = 0 then (1 : ℂ_[L.l]) else ep) •
          (fun x : Fin L.N0 × Fin L.N1 => (MvPowerSeries.X (0, x) : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l])) (a, b)) be := by
      intro a b
      congr 1
      funext s
      split_ifs
      · rw [one_smul]
      · rw [MvPowerSeries.smul_eq_C_mul]
    have hexpo : ((sg / 2) • ∑ a : Fin L.N0, ∑ b : Fin L.N1,
        MvPowerSeries.subst (fun s : ZMod 2 => if s = 0 then
          (MvPowerSeries.X (0, a, b) : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l])
        else MvPowerSeries.C ep * MvPowerSeries.X (0, a, b)) be) =
        OneGauss.expo (fun x : Fin L.N0 × Fin L.N1 => (MvPowerSeries.X (0, x) : MvPowerSeries (V1 L.N0 L.N1) ℂ_[L.l]))
          sg ep be := by
      unfold OneGauss.expo
      rw [Fintype.sum_prod_type]
      simp only [hE]
    show MvPowerSeries.subst Pπ (DworkPowerSeriesWeights.mvExp _) = _
    rw [hexpo, subst_mvExp hπ _ (OneGauss.cc_expo _ (fun x => MvPowerSeries.constantCoeff_X _) _ _ _ hbe),
      OneGauss.subst_expo hπ _ (fun x => MvPowerSeries.constantCoeff_X _)]
    congr 2
    funext x
    rw [MvPowerSeries.subst_X hπ]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
