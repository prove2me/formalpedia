-- Prove2me | solution 1 for GlobalTheory.BranchNorm.brNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:43.283423+00:00
-- url     : https://prove2.me/submissions/fcf9129a-2c22-4c3b-993e-ec7c3acf48c0

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_BranchNorm_cBr_ne
import Theorems.hex_b8.hex_c0.Thm_GlobalTheory_BranchNorm_kapBr_pos
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_BranchNorm_kapBr_map
import Theorems.hex_be.hex_67.Thm_GlobalTheory_BranchNorm_br_tr
import Theorems.hex_23.hex_0e.Thm_GlobalTheory_BranchNorm_norm_le
import Theorems.hex_6d.hex_61.Thm_GlobalTheory_BranchNorm_pairK_pos
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_BranchNorm_pairK_star
import Theorems.hex_16.hex_01.Thm_GlobalTheory_BranchNorm_exists_GL
import Theorems.hex_65.hex_40.Thm_GlobalTheory_BranchNorm_IsBlock_posDef
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_BranchNorm_adjoint
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_0e.hex_aa.Thm_Formalism_L2_DIV_IsAbsIrrChar_star_eq
import Theorems.hex_a2.hex_03.Thm_Formalism_L2_DIV_pairingBExtremal_holds
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4f.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_sumGram_entries
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms GlobalTheory.BranchFormula
namespace GlobalTheory.BranchNorm
theorem _root_.solution : BrNorm := by
  intro K _ _ s hs ι _ N n hN lam sg hI hS G' hG' g t T hT ht
  subst hN
  have : CharZero K := (RingHom.charZero_iff s.injective).2 inferInstance
  have ht0 : ∀ τ, 0 < ‖s (t τ)‖ ^ 2 := fun τ => by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => hT.ne' ?_
    have := ht τ
    rw [← h] at this
    exact_mod_cast (by simpa using this.symm : (T : ℂ) = 0)
  have hg : ∀ τ, s (g τ) = ((T / ‖s (t τ)‖ ^ 2 : ℝ) : ℂ) := fun τ => by
    rw [Complex.ofReal_div, ← ht τ, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ht0 τ).ne')]
  have hg0 : ∀ τ, 0 < s (g τ) := fun τ => by rw [hg]; exact Complex.zero_lt_real.2 (div_pos hT (ht0 τ))
  have hb : ∀ τ, IsBlock rfl (sumGram (n + 1) (G' τ) (g τ)) (G' τ) (g τ) := fun τ => sumGram_entries rfl _ _
  have hG : ∀ τ, ((sumGram (n + 1) (G' τ) (g τ)).map s).PosDef := fun τ =>
    IsBlock.posDef (A := (G' τ).map s) (t := s (g τ)) ⟨fun a b => congrArg s ((hb τ).1 a b),
      fun a => ⟨(congrArg s ((hb τ).2.1 a).1).trans (map_zero s), (congrArg s ((hb τ).2.1 a).2).trans (map_zero s)⟩,
      congrArg s (hb τ).2.2⟩ (hG' τ) (hg0 τ)
  choose u' hu' using fun τ => exists_GL s (hG' τ)
  choose u hu using fun τ => exists_GL s (hG τ)
  have hA := adjoint hI hS u' u g t (fun τ h => (hg0 τ).ne' (by rw [h, map_zero])) fun τ => by rw [hu, hu']; exact hb τ
  simp only [hu, hu'] at hA
  set A := star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) • tr K lam sg with hAdef
  set k : K := (∏ τ, t τ ^ (-nBr (lam τ) (sg τ))) * star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) *
    ((∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) * brConst rfl K lam sg) with hkdef
  have hPA : ∀ y, brAt rfl lam sg t (A y) = k • y := fun y => by
    rw [brAt, hAdef, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, br_tr hI hS, smul_smul, smul_smul]
  have hk : s k = (brSq rfl lam sg T : ℝ) := by
    simp only [hkdef, brSq, brConst, map_mul, map_prod, hs, star_prod, map_zpow₀, star_zpow₀, map_intCast, kapBr_map,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have e1 : ((kapBr ℝ rfl (lam τ) (sg τ) : ℝ) : ℂ) = kapBr ℂ rfl (lam τ) (sg τ) := kapBr_map Complex.ofRealHom
    have e2 : s (t τ) * star (s (t τ) * s (g τ)) = (T : ℂ) := by
      rw [star_mul', (IsSelfAdjoint.of_nonneg (hg0 τ).le).star_eq, ← mul_assoc, ← ht τ, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_zpow, e2]
    push_cast
    rw [e1]
    ring
  have hκ : 0 < brSq rfl lam sg T := Finset.prod_pos fun τ _ => mul_pos (zpow_pos hT _)
    (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.2 (cBr_ne (hI τ)))) (kapBr_pos (hI τ) (hS τ)))
  have hAA : ∀ y y', s (pairK lam (fun τ => sumGram (n + 1) (G' τ) (g τ)) (A y) (A y')) =
      (brSq rfl lam sg T : ℝ) * s (pairK sg G' y y') := fun y y' => by
    rw [hA, hPA, map_smul, smul_eq_mul, map_mul, hk]
  refine ⟨hκ, ⟨A, hA, hAA⟩, fun f => norm_le s hs _ _ (pairK_star s hs lam hG) (pairK_star s hs sg hG')
    (pairK_pos s hs lam hG) _ A hA hk hκ hPA f, A (hiV K sg), fun h0 => ?_, ?_⟩
  · have h1 := hPA (hiV K sg)
    rw [h0, map_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · rw [h, map_zero] at hk
      exact hκ.ne (by exact_mod_cast hk)
    · have h2 := pairingBExtremal_holds K ι n sg 1
      have h3 : extVV K sg = 0 := congrArg Subtype.val h
      rw [extVV, ten] at h3
      rw [ten, h3] at h2
      simp at h2
  · rw [nrmSq, nrmSq, hAA, hPA, map_smul, (pairK sg G').map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul s k, hk, map_mul s, starRingEnd_apply, hs, hk]
    simp
end GlobalTheory.BranchNorm
