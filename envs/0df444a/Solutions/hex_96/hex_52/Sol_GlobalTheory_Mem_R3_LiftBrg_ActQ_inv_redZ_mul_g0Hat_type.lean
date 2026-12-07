-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftBrg.ActQ.inv_redZ_mul_g0Hat_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:45.936377+00:00
-- url     : https://prove2.me/submissions/288ab40b-7f8e-4a59-82e0-5b1ebd51286b

import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionConjFrameEqCastReductionAtLevelPrimeStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterInvMulDiagEmbeddingEqCharDetStatement
import Definitions.hex_86.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlockStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterComplexEqLevelCharacterStatement
import Definitions.hex_6a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistResidueCharacterComplexEqLevelCharacterStatement
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagLiftTranslationMemTypeLevelCharacter
import Theorems.hex_e0.hex_be.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_inv_mul_diag_mem_HKV
import Theorems.hex_69.hex_58.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_inv_mem_HQ
import Theorems.hex_9b.hex_5a.Thm_P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_lev_lam_congr__4909202546b0
import Theorems.hex_24.hex_37.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_inv_chr_apply
import Theorems.hex_77.hex_de.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_prod_of_mem_or
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_e2.hex_a2.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_redQ_apply
import Theorems.hex_25.hex_42.Thm_GlobalTheory_Mem_R3_tup_ixOf
import Theorems.hex_84.hex_47.Thm_GlobalTheory_NormOneUnit_disjoint_vGs_QE
import Theorems.hex_d7.hex_5c.Thm_GlobalTheory_T_column_character_complex_eq_level_character
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_T_levelCharacter_inv_mul_diagEmbedding_eq_char_det
import Theorems.hex_e4.hex_d0.Thm_GlobalTheory_T_reduction_conj_frame_eq_cast_reduction_at_level_prime
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_T_twist_residue_character_complex_eq_level_character
import Theorems.hex_f0.hex_a6.Thm_GlobalTheory_T_upperParahoric_character_inv_eq_inv_det_block
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.LiftBrg.ActQ
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r), I.Ok → ValsIn I → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → ∀ (i : Fin X.toD7.R.m) (t : TupU I U) (A k : GL (Fin X.B.R.nV) (LiftBrg.EA X)), LiftBrg.FrameOK X I U i t A k →
    ∀ κ : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).Q,
      ∃ hh : (LiftBrg.ActQ.redZ X I U L i t A k κ)⁻¹ *
          Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (LiftBrg.ActQ.redQ X I U L eG i t κ) ∈
          (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp,
        X.toD7.what₂.embLL (((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.chr ⟨_, hh⟩ : X.B.fields.Kˣ) : X.B.fields.K) =
          (((levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).ch κ : ℂˣ) : ℂ) := by
  intro X px I U L eG hI hV hL hG i t A k hF κ
  classical
  set y := Formalism.UG.bc (swapAE X.toD7) ((κ : Bridge.Gf (Vc X.toD7 i)) : GL (Fin (Vc X.toD7 i).rank) _) with hy
  have hQ : y ∈ Formalism.L2.DIV.parLev X.toD7.sp.cm (Vc X.toD7 i).gram (L.βV i) (L.datVt i t) := mem_parLev_of_Q X I U L i t κ
  have hZ : ∀ w, redZ X I U L i t A k κ w =
      LiftBrg.castGL (LiftBrg.rkEq X i).symm (Formalism.L2.DIV.redFn (L.βV i) w.1 y) := GlobalTheory.T.reduction_conj_frame_eq_cast_reduction_at_level_prime X px I U L hL i t A k hF κ
  have hn : X.B.R.nV = X.B.R.r + X.B.R.t := rfl
  have hgg : ∀ (w : Pl X.toD7.host.E) (hw : w ∈ (X.B.primes px).vGs) (hPg : w ∈ L.Pg) (z : G0 L.Pg X.toD7.R.r),
      (eG.symm z) ⟨w, hw⟩ = z ⟨w, hPg⟩ := fun w hw hPg z => by
    rw [← hG (eG.symm z) w hw hPg, MulEquiv.apply_symm_apply]
  have hG1 : ∀ (w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) (hw : w.1 ∈ (X.B.primes px).vGs),
      Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (redQ X I U L eG i t κ) w =
        Formalism.L2.Col.diagEmb (𝓞 X.B.fields.E ⧸ w.1.asIdeal) (Formalism.L2.Col.r_le_nV X.B.R)
          (Formalism.L2.DIV.upperLeftBlock (L.datVt i t).hr (Formalism.L2.DIV.redFn (L.βV i) w.1 y)) := fun w hw => by
    have hPg : w.1 ∈ L.Pg := by rw [hL.Pg]; exact hw
    rw [Formalism.L2.Col.unipotentGroupBlockEmbedding, MonoidHom.comp_apply, Formalism.L2.Col.extGLG_of_mem _ w hw]
    show Formalism.L2.Col.diagEmb _ (Formalism.L2.Col.r_le_nV X.B.R) ((redQ X I U L eG i t κ) ⟨w.1, hw⟩) = _
    rw [redQ_apply, hgg w.1 hw hPg]
    rfl
  have hG2 : ∀ (w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) (hw : w.1 ∉ (X.B.primes px).vGs),
      Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (redQ X I U L eG i t κ) w = 1 := fun w hw => by
    rw [Formalism.L2.Col.unipotentGroupBlockEmbedding, MonoidHom.comp_apply, Formalism.L2.Col.extGLG_of_not _ w hw]
  have eQ : L.Q t = Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) := by
    rw [hL.Q t]
    simp only [ColIn.Q, tup_ixOf]
    rfl
  have hwQ : ∀ (w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1), w.1 ∉ (X.B.primes px).vGs →
      w.1 ∈ Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) := fun w hw =>
    (Finset.mem_union.1 w.2).resolve_left hw
  have hM1 : ∀ (w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) (hw : w.1 ∈ (X.B.primes px).vGs),
      Formalism.L2.DIV.redFn (L.βV i) w.1 y ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) := fun w hw => by
    have hPg : w.1 ∈ (L.datVt i t).Pg := by show w.1 ∈ L.Pg; rw [hL.Pg]; exact hw
    exact Formalism.L2.DIV.parLev_g hQ hPg
  have hM2 : ∀ (w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) (hw : w.1 ∉ (X.B.primes px).vGs),
      Formalism.L2.DIV.redFn (L.βV i) w.1 y ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 X.B.R.r) := fun w hw => by
    have hq : w.1 ∈ (L.datVt i t).Q := by show w.1 ∈ L.Q t; rw [eQ]; exact hwQ w hw
    exact Formalism.L2.DIV.parLev_q hQ hq
  have hmem : ∀ w, ((redZ X I U L i t A k κ)⁻¹ *
      Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (redQ X I U L eG i t κ)) w ∈
        (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).H := fun w => by
    show (redZ X I U L i t A k κ w)⁻¹ * _ ∈ (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).H
    rw [hZ w]
    by_cases hw : w.1 ∈ (X.B.primes px).vGs
    · rw [Formalism.L2.Col.mtTyKK, Formalism.L2.Col.LevFam.glue_of_mem _ _ w hw, hG1 w hw]
      exact castGL_inv_mul_diag_mem_HKV _ hn _ _ _ (hM1 w hw)
    · rw [Formalism.L2.Col.mtTyKK, Formalism.L2.Col.LevFam.glue_of_not _ _ w hw, hG2 w hw]
      exact castGL_inv_mem_HQ _ hn _ (hM2 w hw)
  refine ⟨mem_inv_grp _ _ hmem, ?_⟩
  rw [inv_chr_apply _ _ hmem]
  set F : Pl X.toD7.host.E → ℂ := fun P => if P ∈ (X.B.primes px).vGs then
      (((L.chi ((i : ℕ) + 1) P)⁻¹ (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ)
    else ((L.xiR t P (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 X.B.R.r) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) with hFdef
  have hF1 : ∀ P (h : P ∈ (X.B.primes px).vGs), F P =
      (((L.chi ((i : ℕ) + 1) P)⁻¹ (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) :=
    fun P h => if_pos h
  have hF2 : ∀ P (h : P ∉ (X.B.primes px).vGs), F P =
      ((L.xiR t P (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 X.B.R.r) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) :=
    fun P h => if_neg h
  have hval : ∀ w, X.toD7.what₂.embLL ((((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).lam ⟨_, hmem w⟩)⁻¹ :
      X.B.fields.Kˣ) : X.B.fields.K) = F w.1 := fun w => by
    by_cases hw : w.1 ∈ (X.B.primes px).vGs
    · have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w = Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hw⟩ := by
        rw [Formalism.L2.Col.mtTyKK, Formalism.L2.Col.LevFam.glue_of_mem _ _ w hw]
      have hz := castGL_inv_mul_diag_mem_HKV (LiftBrg.rkEq X i).symm hn (L.datVt i t).hr (Formalism.L2.Col.r_le_nV X.B.R) _ (hM1 w hw)
      have ex : ((redZ X I U L i t A k κ)⁻¹ *
          Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (redQ X I U L eG i t κ)) w =
          (LiftBrg.castGL (LiftBrg.rkEq X i).symm (Formalism.L2.DIV.redFn (L.βV i) w.1 y))⁻¹ *
            Formalism.L2.Col.diagEmb _ (Formalism.L2.Col.r_le_nV X.B.R) (Formalism.L2.DIV.upperLeftBlock (L.datVt i t).hr (Formalism.L2.DIV.redFn (L.βV i) w.1 y)) := by
        show (redZ X I U L i t A k κ w)⁻¹ * _ = _
        exact congrArg₂ (· * ·) (congrArg (·⁻¹) (hZ w)) (hG1 w hw)
      rw [lev_lam_congr' e (hmem w) hz ex]
      have key : (Formalism.L2.Col.mtTyK I.Ch ((i : ℕ) + 1) ⟨w.1, hw⟩).lam ⟨_, hz⟩ =
          Formalism.L2.Col.chiAt I.Ch ⟨w.1, hw⟩ (i : ℕ) (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) 1 (Formalism.L2.DIV.redFn (L.βV i) w.1 y)) :=
        GlobalTheory.T.levelCharacter_inv_mul_diagEmbedding_eq_char_det (LiftBrg.rkEq X i).symm hn (L.datVt i t).hr (Formalism.L2.Col.r_le_nV X.B.R) _ (hM1 w hw) _ hz
      rw [key, Units.val_inv_eq_inv_val]
      erw [map_inv₀]
      rw [hF1 _ hw, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      exact congrArg (·⁻¹) (GlobalTheory.T.column_character_complex_eq_level_character X px I U L hI hL i w.1 hw _)
    · have e : Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w =
          Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K)) ⟨w.1, hwQ w hw⟩ := by
        rw [Formalism.L2.Col.mtTyKK, Formalism.L2.Col.LevFam.glue_of_not _ _ w hw]
      have hz := castGL_inv_mem_HQ (LiftBrg.rkEq X i).symm hn _ (hM2 w hw)
      have ex : ((redZ X I U L i t A k κ)⁻¹ *
          Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (redQ X I U L eG i t κ)) w =
          (LiftBrg.castGL (LiftBrg.rkEq X i).symm (Formalism.L2.DIV.redFn (L.βV i) w.1 y) :
            GL (Fin X.B.R.nV) (𝓞 X.B.fields.E ⧸ w.1.asIdeal))⁻¹ * 1 := by
        show (redZ X I U L i t A k κ w)⁻¹ * _ = _
        exact congrArg₂ (· * ·) (congrArg (·⁻¹) (hZ w)) (hG2 w hw)
      rw [lev_lam_congr' e (hmem w) hz ex]
      have key : (Formalism.L2.Col.mtTyQ X.B.R (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) (Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K))
          ⟨w.1, hwQ w hw⟩).lam ⟨_, hz⟩ =
          (Formalism.L2.DIV.resChar (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K) w.1
            (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 X.B.R.r) 1 (Formalism.L2.DIV.redFn (L.βV i) w.1 y)))⁻¹ :=
        GlobalTheory.T.upperParahoric_character_inv_eq_inv_det_block (LiftBrg.rkEq X i).symm hn _ (hM2 w hw) _ hz
      rw [key, inv_inv, hF2 _ hw]
      exact GlobalTheory.T.twist_residue_character_complex_eq_level_character X px I U L hI hV hL t w.1 (hwQ w hw) _
  have hdis : Disjoint (X.B.primes px).vGs (Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K)) :=
    GlobalTheory.NormOneUnit.disjoint_vGs_QE t.1 (GlobalTheory.Mem.Col2.base_fields_primes_ok X.B px).2.1 hI.sel_ok hI.g_mem
  have eL : X.toD7.what₂.embLL ((∏ w, ((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1) w).lam ⟨_, hmem w⟩)⁻¹ :
      X.B.fields.Kˣ) : X.B.fields.K) = ∏ w : Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1, F w.1 := by
    rw [Units.coe_prod]
    erw [map_prod]
    exact Finset.prod_congr rfl fun w _ => hval w
  have eR : (((levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).ch κ : ℂˣ) : ℂ) =
      (∏ P ∈ L.Pg, (((L.chi ((i : ℕ) + 1) P)⁻¹
        (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ)) *
      ∏ P ∈ L.Q t, ((L.xiR t P (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 X.B.R.r) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) := by
    show ((Formalism.L2.DIV.levFn (L.βV i) (flagL (L.datVt i t)) y : ℂˣ) : ℂ) = _
    have e0 : Formalism.L2.DIV.ext1 (flagL (L.datVt i t)).P.H (flagL (L.datVt i t)).P.chi
        (Formalism.L2.DIV.rTup (L.βV i) (flagL (L.datVt i t)) y) = 1 := by
      unfold Formalism.L2.DIV.ext1
      split_ifs <;> rfl
    unfold Formalism.L2.DIV.levFn
    rw [e0, one_mul, Units.val_mul]
    congr 1
    · rw [Units.coe_prod]
      exact Finset.prod_congr rfl fun P _ => congrArg Units.val (Finset.prod_range_one _)
    · rw [Units.coe_prod]
      rfl
  have hA : ∏ P ∈ (X.B.primes px).vGs, F P =
      ∏ P ∈ L.Pg, (((L.chi ((i : ℕ) + 1) P)⁻¹
        (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf X.B.R.r X.B.R.t) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) := by
    rw [hL.Pg]
    exact Finset.prod_congr rfl fun P hP => hF1 P hP
  have hB : ∏ P ∈ Formalism.L2.Col.QE I.sel (t.1 : Formalism.L2.DIV.Chr X.B.fields.F X.B.fields.E X.B.fields.K), F P =
      ∏ P ∈ L.Q t, ((L.xiR t P (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 X.B.R.r) 1 (Formalism.L2.DIV.redFn (L.βV i) P y)) : ℂˣ) : ℂ) := by
    rw [eQ]
    exact Finset.prod_congr rfl fun P hP => hF2 P (Finset.disjoint_right.1 hdis hP)
  rw [eL]
  exact (Finset.prod_coe_sort _ F).trans ((prod_of_mem_or (fun x => Finset.mem_union) hdis F).trans
    ((congrArg₂ (· * ·) hA hB).trans eR.symm))
end GlobalTheory.Mem.R3.LiftBrg.ActQ
