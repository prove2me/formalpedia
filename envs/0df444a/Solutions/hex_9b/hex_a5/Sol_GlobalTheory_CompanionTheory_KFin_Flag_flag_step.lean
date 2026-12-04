-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.flag_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:06.202269+00:00
-- url     : https://prove2.me/submissions/376b2c76-aba3-4963-a58f-ec743fc6aca2

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_90.hex_86.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_smul_left
import Theorems.hex_85.hex_14.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_sub_left
import Theorems.hex_1f.hex_b6.Thm_GlobalTheory_CompanionTheory_KFin_Flag_mem_pullLat
import Theorems.hex_85.hex_a5.Thm_GlobalTheory_CompanionTheory_KFin_Flag_decomp
import Theorems.hex_1a.hex_ee.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_projV
import Theorems.hex_74.hex_17.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_partner
import Theorems.hex_59.hex_da.Thm_GlobalTheory_CompanionTheory_KFin_Flag_coe_projP
import Theorems.hex_7e.hex_99.Thm_GlobalTheory_CompanionTheory_KFin_Flag_isMaxEven_pullLat
import Theorems.hex_e5.hex_ea.Thm_GlobalTheory_CompanionTheory_KFin_Flag_isMaxEven_resLat
import Theorems.hex_83.hex_2b.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_glue
import Theorems.hex_18.hex_34.Thm_GlobalTheory_CompanionTheory_KFin_Flag_mem_iff_lift
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_be.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_herm_smul_left
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5e.hex_5d.Thm_GlobalTheory_UnitaryGlue_exists_glue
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_6d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_left
import Theorems.hex_65.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_right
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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


attribute [local simp] GlobalTheory.CompanionTheory.KFin.Flag.coe_projP

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (hR : IsHermRing c 𝔬) [Module.Finite R V] (H : IsHerm c h) (P : IsPerfect h)
    (ih : ∀ x y, IsHyp h x y → Good c 𝔬 (resForm h (perp H x y)))
    {r : ℕ} (x y : Fin (r + 1) → V) (hf : IsFrame h x y) {L L' : Submodule 𝔬 V}
    (hL : IsMaxEven c 𝔬 h L) (hL' : IsMaxEven c 𝔬 h L') :
    ∃ p : V ≃ₗ[R] V, IsIsomOnto 𝔬 h p L L' ∧
        ∀ j, p (x j) ∈ Submodule.span R (x '' {i | i ≤ j}) := by
  have hxx0 : h (x 0) (x 0) = 0 := hf.xx 0 0
  have hxy0 : h (x 0) (y 0) = 1 := by simpa using hf.xy 0 0
  obtain ⟨u, hu, b, hbL, haL, hyp⟩ := exists_partner hR H hL hxx0 hxy0
  obtain ⟨u', hu', b', hbL', haL', hyp'⟩ := exists_partner hR H hL' hxx0 hxy0
  obtain ⟨a, ha⟩ : ∃ a, a = u • x 0 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = u' • x 0 := ⟨_, rfl⟩
  rw [← ha] at haL hyp
  rw [← ha'] at haL' hyp'

  have aperp : ∀ z, h (x 0) z = 0 → h a z = 0 := fun z hz => by
    rw [ha, herm_smul_left H, hz, mul_zero]
  have a'perp : ∀ z, h a z = 0 → h a' z = 0 := fun z hz => by
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have : x 0 = v • a := by rw [ha, smul_smul, hv, one_smul]
    rw [ha', herm_smul_left H, this, herm_smul_left H, hz]; ring

  let ψ : perp H a b →ₗ[R] V :=
    (perp H a b).subtype - ((linForm H b') ∘ₗ (perp H a b).subtype).smulRight a'
  have ψa : ∀ m : perp H a b, ψ m = (m : V) - h b' m • a' := fun m => by simp [ψ]
  have mpa : ∀ m : perp H a b, h a' m = 0 := fun m => a'perp _ ((mem_perp H).1 m.2).1
  have hψ : ∀ s t, h (ψ s) (ψ t) = h s t := fun s t => by
    have : h s a' = 0 := by rw [H.symm a' s, mpa, map_zero]
    rw [ψa, ψa, herm_sub_left H, herm_sub_right H, herm_sub_right H, herm_smul_left H,
      herm_smul_left H, H.smul_right, H.smul_right, mpa, this, hyp'.xx]
    ring
  have hψ' : ∀ s, ψ s ∈ perp H a' b' := fun s => by
    rw [mem_perp H, ψa, herm_sub_right H, herm_sub_right H, H.smul_right, H.smul_right, mpa,
      hyp'.xx, hyp'.yx H]
    constructor <;> ring
  obtain ⟨T, hT, hTa, hTb, hTz⟩ := exists_glue hR H P hyp hyp' ψ hψ hψ'
  have hL₂ := isMaxEven_pullLat H hT hL'
  have ha₂ : a ∈ pullLat 𝔬 T L' := by rw [mem_pullLat, hTa]; exact haL'
  have hb₂ : b ∈ pullLat 𝔬 T L' := by rw [mem_pullLat, hTb]; exact hbL'

  have hax : ∀ j : Fin r, h a (x j.succ) = 0 := fun j => aperp _ (hf.xx _ _)
  have hay : ∀ j : Fin r, h a (y j.succ) = 0 := fun j => aperp _ (by
    rw [hf.xy, if_neg (Fin.succ_ne_zero j).symm])
  let w : Fin r → perp H a b := fun j => ⟨projV H a b (x j.succ), projV_mem H hyp _⟩
  let v : Fin r → perp H a b := fun j => ⟨projV H a b (y j.succ), projV_mem H hyp _⟩
  have fr : IsFrame (resForm h (perp H a b)) w v := {
    xx := fun i j => by
      change h (projV H a b _) (projV H a b _) = 0
      rw [herm_projV H hyp, hax, hax, hf.xx]; simp
    yy := fun i j => by
      change h (projV H a b _) (projV H a b _) = 0
      rw [herm_projV H hyp, hay, hay, hf.yy]; simp
    xy := fun i j => by
      change h (projV H a b _) (projV H a b _) = _
      rw [herm_projV H hyp, hax, hay, hf.xy]
      simp [Fin.succ_inj] }
  obtain ⟨p₂, ⟨hp₂, hmem⟩, hflag⟩ := ih a b hyp r w v fr _ _
    (isMaxEven_resLat hR H hyp hL haL hbL) (isMaxEven_resLat hR H hyp hL₂ ha₂ hb₂)
  obtain ⟨q, hq, hqa, hqb, hqz⟩ := exists_glue hR H P hyp hyp
    ((perp H a b).subtype ∘ₗ p₂.toLinearMap) (fun s t => hp₂ s t)
    (fun s => (p₂ s).2)
  have flagMono : ∀ {i j : Fin (r + 1)}, i ≤ j → Submodule.span R (x '' {k | k ≤ i}) ≤
      Submodule.span R (x '' {k | k ≤ j}) := fun hij =>
    Submodule.span_mono (Set.image_mono fun _ hk => le_trans hk hij)
  have xF : ∀ {i j : Fin (r + 1)}, i ≤ j → x i ∈ Submodule.span R (x '' {k | k ≤ j}) :=
    fun hij => Submodule.subset_span ⟨_, hij, rfl⟩
  have aF : ∀ j : Fin (r + 1), a ∈ Submodule.span R (x '' {k | k ≤ j}) := fun j => by
    rw [ha]; exact Submodule.smul_mem _ _ (xF (Fin.zero_le j))
  have a'F : ∀ j : Fin (r + 1), a' ∈ Submodule.span R (x '' {k | k ≤ j}) := fun j => by
    rw [ha']; exact Submodule.smul_mem _ _ (xF (Fin.zero_le j))
  have projF : ∀ j : Fin r, projV H a b (x j.succ) = x j.succ - h b (x j.succ) • a := fun j => by
    rw [projV_apply, hax]; simp
  have wF : ∀ (i : Fin r) (j : Fin r), i ≤ j →
      ((w i : perp H a b) : V) ∈ Submodule.span R (x '' {k | k ≤ j.succ}) := fun i j hij => by
    change projV H a b (x i.succ) ∈ _
    rw [projF]
    exact Submodule.sub_mem _ (xF (Fin.succ_le_succ_iff.2 hij)) (Submodule.smul_mem _ _ (aF _))
  have TF : ∀ i : Fin (r + 1), T (x i) ∈ Submodule.span R (x '' {k | k ≤ i}) := fun i => by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨v', hv⟩ := hu.exists_left_inv
      have : x 0 = v' • a := by rw [ha, smul_smul, hv, one_smul]
      rw [this, map_smul, hTa]
      exact Submodule.smul_mem _ _ (a'F _)
    | succ j =>
      have e := decomp H a b (x j.succ)
      rw [e, map_add, map_add, map_smul, map_smul, hTa, hTb, hax, zero_smul, add_zero]
      obtain ⟨m, hm⟩ : ∃ m : perp H a b, (m : V) = projV H a b (x j.succ) :=
        ⟨⟨_, projV_mem H hyp _⟩, rfl⟩
      have hmF : (m : V) ∈ Submodule.span R (x '' {k | k ≤ j.succ}) := by
        rw [hm, projF]
        exact Submodule.sub_mem _ (xF le_rfl) (Submodule.smul_mem _ _ (aF _))
      rw [← hm, hTz, ψa]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (a'F _))
        (Submodule.sub_mem _ hmF (Submodule.smul_mem _ _ (a'F _)))
  have qF : ∀ i : Fin (r + 1), q (x i) ∈ Submodule.span R (x '' {k | k ≤ i}) := fun i => by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨v', hv⟩ := hu.exists_left_inv
      have : x 0 = v' • a := by rw [ha, smul_smul, hv, one_smul]
      rw [this, map_smul, hqa]
      exact Submodule.smul_mem _ _ (aF _)
    | succ j =>
      have e := decomp H a b (x j.succ)
      rw [e, map_add, map_add, map_smul, map_smul, hqa, hqb, hax, zero_smul, add_zero]
      have := hqz ⟨_, projV_mem H hyp (x j.succ)⟩
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (aF _)) ?_
      rw [this]
      change ((p₂ (w j) : perp H a b) : V) ∈ _
      have hle : Submodule.span R (w '' {i | i ≤ j}) ≤
          (Submodule.span R (x '' {k | k ≤ j.succ})).comap (perp H a b).subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact wF i j hi
      exact hle (hflag j)
  refine ⟨q.trans T, ⟨fun s t => ?_, fun z => ?_⟩, fun j => ?_⟩
  · change h (T (q s)) (T (q t)) = _
    rw [hT, hq]
  · change z ∈ L ↔ T (q z) ∈ L'
    rw [← mem_pullLat (p := T)]
    refine mem_iff_lift H hyp hL.2.1 hL₂.2.1 haL hbL ha₂ hb₂ q hq hqa hqb (fun m => ?_) z
    rw [hqz]
    exact hmem m
  · change T (q (x j)) ∈ _
    have : Submodule.span R (x '' {k | k ≤ j}) ≤
        (Submodule.span R (x '' {k | k ≤ j})).comap T.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact flagMono hi (TF i)
    exact this (qF j)
end GlobalTheory.CompanionTheory.KFin.Flag
