-- Prove2me | solution 1 for GlobalTheory.GlueCount.glue_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:29.235523+00:00
-- url     : https://prove2.me/submissions/3de3f4a4-6b7f-47e8-90cc-49a7b8957baa

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatum
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumTransversalEqTsumOrbitQuotientGeneral
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesHermitianTermsStatement
import Definitions.hex_5c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumInvStabilizerEqTsumMulFiberStatement
import Definitions.hex_43.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesLocalDataUnimodularStatement
import Definitions.hex_bb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalLatticesCountEqProdLocalCountsBadPlacesStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumRationalClassesEqProdLocalSumsStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryFixingSpanPreservesGluedLatticesStatement
import Definitions.hex_b8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalDataStatement
import Definitions.hex_b9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocal
import Theorems.hex_bb.hex_2c.Thm_GlobalTheory_GlueCount_mem_isometriesFixingBothFrames_iff_unitriangular
import Theorems.hex_17.hex_a8.Thm_GlobalTheory_GlueCount_glue_stable
import Theorems.hex_ec.hex_2f.Thm_GlobalTheory_GlueCount_loc_ext
import Theorems.hex_b6.hex_ba.Thm_GlobalTheory_GlueCount_stab_finite
import Theorems.hex_6b.hex_25.Thm_GlobalTheory_GlueCount_locSet_encard_rel
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_GlueCount_encard_stab_smul
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_00.Thm_Formalism_HermitianLattices_Ext_L3_BoxSum_tsum_eq
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_InnerDatumAct_moves_act
import Theorems.hex_43.hex_56.Thm_GlobalTheory_InnerDatumAct_moves_comp
import Theorems.hex_f4.hex_d8.Thm_GlobalTheory_InnerDatumAct_moves_one
import Theorems.hex_e6.hex_32.Thm_GlobalTheory_InnerDatumAct_moves_unique
import Theorems.hex_45.hex_e7.Thm_GlobalTheory_StabFin_stab_finite
import Theorems.hex_36.hex_e3.Thm_GlobalTheory_T_globalLattices_count_eq_prod_localCounts_badPlaces
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_T_mem_gluedLattices_iff_existsUnique_localDatum
import Theorems.hex_35.hex_3c.Thm_GlobalTheory_T_tsum_inv_card_stabilizer_eq_tsum_mul_card_fiber
import Theorems.hex_9f.hex_1d.Thm_GlobalTheory_T_tsum_rationalClasses_eq_prod_localSums
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_tsum_transversal_eq_tsum_orbitQuotient
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlueCount
namespace GlobalTheory.GlueCount
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (u u' : D.what₂.Word) (F G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (d0 : Dat Z FP), 4 * D.R.rS + 7 ≤ D.R.k → BaseOK (Tu D u) (Tu D u') F F' P d0 → StdOff Z P F G F' G' → TotPos (Gval F F') → ∀ (R : ∀ p, LocNG.Reps (FP p)) (V : ℝ), 0 ≤ V → MassLaw F F' P d0 V → ∀ s : Finset (LV D), Glue G G' s → ENNReal.ofReal (glueSum G G' s) = ENNReal.ofReal V * ∏ p ∈ P, locSum G G' p (R p) (d0 p) := by
  intro D Z FP u u' F G F' G' P d0 hk hB hS hTP R V hV hM s hs
  set Γ := Formalism.L2.SG.Pf.Cnt.isomFix (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') with hΓ
  have hH0 : ∀ g : GV D, g ∈ H0 F F' ↔ g ∈ Γ := mem_isometriesFixingBothFrames_iff_unitriangular D F G F' G' hS.1 hS.2.1

  letI actL : MulAction Γ (LV D) :=
    { smul := fun g Λ => Formalism.HermitianLatticesTheory.gmap g.1 Λ
      one_smul := fun Λ => by
        show Λ.map (((1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) = Λ
        exact Submodule.map_id Λ
      mul_smul := fun a b Λ => by
        show Λ.map (((a.1 * b.1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) =
          (Λ.map (((b.1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E))).map
            (((a.1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E))
        rw [← Submodule.map_comp]
        rfl }
  have hsmulL : ∀ (g : Γ) (Λ : LV D), g • Λ = Formalism.HermitianLatticesTheory.gmap g.1 Λ := fun _ _ => rfl

  set GS := Formalism.L2.SG.Pf.Cnt.GlueSet (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') (Formalism.L2.SG.Pf.Cnt.MMof D G.fl G') with hGS
  have hstab : ∀ (g : Γ) (Λ : LV D), Λ ∈ GS → g • Λ ∈ GS := fun g Λ hΛ =>
    glue_stable D _ _ g.1 g.2 Λ hΛ
  letI actS : MulAction Γ {Λ : LV D // Λ ∈ GS} :=
    { smul := fun g x => ⟨g • x.1, hstab g x.1 x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Γ x.1)
      mul_smul := fun a b x => Subtype.ext (mul_smul a b x.1) }
  have hsmulS : ∀ (g : Γ) (x : {Λ : LV D // Λ ∈ GS}), (g • x).1 = Formalism.HermitianLatticesTheory.gmap g.1 x.1 := fun _ _ => rfl

  have hext : ∀ (g : Γ) (p : PlF D), ∃ g', GlobalTheory.Unfold.Ext p g.1 g' ∧ GlobalTheory.InnerDatumAct.InU (FP p) g' ∧
      ∀ g'', GlobalTheory.Unfold.Ext p g.1 g'' → g'' = g' := fun g p =>
    loc_ext D Z FP u u' F F' hB.1 g.1 ((hH0 g.1).2 g.2) p
  let ex : (g : Γ) → (p : PlF D) → (Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) := fun g p => (hext g p).choose
  have hexE : ∀ g p, GlobalTheory.Unfold.Ext p g.1 (ex g p) := fun g p => (hext g p).choose_spec.1
  have hexU : ∀ g p, GlobalTheory.InnerDatumAct.InU (FP p) (ex g p) := fun g p => (hext g p).choose_spec.2.1
  have hexu : ∀ g p g'', GlobalTheory.Unfold.Ext p g.1 g'' → g'' = ex g p := fun g p => (hext g p).choose_spec.2.2
  let sm : Γ → Dat Z FP → Dat Z FP := fun g y p => GlobalTheory.InnerDatumAct.act (hexU g p) (y p)
  have keyY : ∀ (g : Γ) (y y' : Dat Z FP), RMoves g.1 y y' ↔ sm g y = y' := by
    intro g y y'
    constructor
    · intro h
      funext p
      obtain ⟨g', hE, hMv⟩ := h p
      rw [hexu g p g' hE] at hMv
      exact GlobalTheory.InnerDatumAct.moves_unique (hexU g p) (GlobalTheory.InnerDatumAct.moves_act _ _) hMv
    · rintro rfl p
      exact ⟨_, hexE g p, GlobalTheory.InnerDatumAct.moves_act _ _⟩
  letI actY : MulAction Γ (Dat Z FP) :=
    { smul := sm
      one_smul := fun y => (keyY 1 y y).1 (fun p => ⟨1, fun x => rfl, GlobalTheory.InnerDatumAct.moves_one _⟩)
      mul_smul := fun a b y => (keyY (a * b) y (sm a (sm b y))).1 (fun p =>
        ⟨ex a p * ex b p, fun x => by
            rw [LinearEquiv.mul_apply, hexE b p x, hexE a p]
            rfl,
          GlobalTheory.InnerDatumAct.moves_comp (hexU b p) (GlobalTheory.InnerDatumAct.moves_act _ _)
            (GlobalTheory.InnerDatumAct.moves_act _ _)⟩) }
  have hRM : ∀ (g : Γ) (y : Dat Z FP), RMoves g.1 y (sm g y) := fun g y => (keyY g y _).2 rfl
  have hGR : ∀ y y' : Dat Z FP, GRel F F' y y' ↔ ∃ g : Γ, sm g y = y' := by
    intro y y'
    constructor
    · rintro ⟨h, hh, hr⟩
      exact ⟨⟨h, (hH0 h).1 hh⟩, (keyY _ _ _).1 hr⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, (hH0 _).2 g.2, hRM g y⟩
  have hstabY : ∀ y : Dat Z FP, stabY F F' y = Subtype.val '' (MulAction.stabilizer Γ y : Set Γ) := by
    intro y
    ext h
    constructor
    · rintro ⟨hh, hr⟩
      exact ⟨⟨h, (hH0 h).1 hh⟩, (keyY _ _ _).1 hr, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(hH0 _).2 g.2, (keyY g y y).2 hg⟩
  have hstabYe : ∀ y : Dat Z FP, (stabY F F' y).encard = (MulAction.stabilizer Γ y : Set Γ).encard := by
    intro y
    rw [hstabY]
    exact Subtype.val_injective.injOn.encard_image

  have hGD := fun Λ => GlobalTheory.T.mem_gluedLattices_iff_existsUnique_localDatum D Z FP u u' F G F' G' P d0 hk hB hS Λ
  let π : {Λ : LV D // Λ ∈ GS} → Dat Z FP := fun x => ((hGD x.1).1.1 x.2).choose
  have hπ : ∀ x : {Λ : LV D // Λ ∈ GS}, x.1 ∈ globSet G G' (π x) := fun x => ((hGD x.1).1.1 x.2).choose_spec
  have hπu : ∀ (x : {Λ : LV D // Λ ∈ GS}) (y : Dat Z FP), x.1 ∈ globSet G G' y → π x = y :=
    fun x y hy => (hGD x.1).2.1 _ _ (hπ x) hy
  have hπeq : ∀ (g : Γ) (x : {Λ : LV D // Λ ∈ GS}), π (g • x) = sm g (π x) := by
    intro g x
    apply hπu
    exact ((hGD x.1).2.2.2 (π x) (sm g (π x)) g.1 ((hH0 _).2 g.2) (hRM g _)).1 (hπ x)
  have hfin : ∀ y : Dat Z FP, (∃ x, π x = y) → Finite (MulAction.stabilizer Γ y) := by
    rintro y ⟨x, rfl⟩
    have h1 := stab_finite D Z FP u u' F G F' G' P d0 hk hB hS hTP x.1 (π x) x.2 (hπ x)
    rw [hstabY] at h1
    exact (h1.of_finite_image Subtype.val_injective.injOn).to_subtype
  have horbit := GlobalTheory.T.tsum_inv_card_stabilizer_eq_tsum_mul_card_fiber π hπeq hfin

  let ι : s → {Λ : LV D // Λ ∈ GS} := fun a => ⟨a.1, hs.1 a.1 a.2⟩
  have hcover : ∀ x : {Λ : LV D // Λ ∈ GS}, True → ∃ (a : s) (g : Γ), g • ι a = x := by
    intro x _
    obtain ⟨Λ₁, ⟨hΛ₁, g, hg, he⟩, -⟩ := hs.2.1 x.1 x.2
    exact ⟨⟨Λ₁, hΛ₁⟩, ⟨g, hg⟩, Subtype.ext he⟩
  have hinj : ∀ a b : s, (∃ g : Γ, g • ι a = ι b) → a = b := by
    rintro a b ⟨g, hg⟩
    apply Subtype.ext
    exact (hs.2.1 b.1 (hs.1 b.1 b.2)).unique ⟨a.2, g.1, g.2, congrArg Subtype.val hg⟩
      ⟨b.2, 1, Γ.one_mem, one_smul Γ b.1⟩
  have htr := (GlobalTheory.tsum_transversal_eq_tsum_orbitQuotient ι (fun _ => True) (fun _ _ _ => trivial)
    (fun _ => trivial) hcover hinj).2 (fun x => ((MulAction.stabilizer Γ x : Set Γ).encard : ℝ≥0∞)⁻¹)
    (fun g x _ => by rw [encard_stab_smul])
  simp only [if_true] at htr
  have hfixS : ∀ x : {Λ : LV D // Λ ∈ GS}, Formalism.L2.SG.Pf.Cnt.stabFix (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') x.1 =
      Subtype.val '' (MulAction.stabilizer Γ x : Set Γ) := by
    intro x
    ext g
    constructor
    · rintro ⟨hg, he⟩
      exact ⟨⟨g, hg⟩, Subtype.ext he, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)⟩
  have hLHS : ENNReal.ofReal (glueSum G G' s) = ∑' a : s, ((MulAction.stabilizer Γ (ι a) : Set Γ).encard : ℝ≥0∞)⁻¹ := by
    unfold glueSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    rw [← Finset.tsum_subtype s]
    congr 1
    funext a
    have hfin' := hs.2.2 a.1 a.2
    have he : (Formalism.L2.SG.Pf.Cnt.stabFix (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') a.1).encard =
        (MulAction.stabilizer Γ (ι a) : Set Γ).encard := by
      rw [hfixS (ι a)]
      exact Subtype.val_injective.injOn.encard_image
    rw [← he, Nat.card_coe_set_eq, ← hfin'.cast_ncard_eq]
    have hpos : 0 < (Formalism.L2.SG.Pf.Cnt.stabFix (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') a.1).ncard :=
      (Set.ncard_pos hfin').2 ⟨1, Γ.one_mem, one_smul Γ a.1⟩
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast]
    simp

  let g0 : Dat Z FP → ℝ≥0∞ := fun y =>
    ((MulAction.stabilizer Γ y : Set Γ).encard : ℝ≥0∞)⁻¹ * ((π ⁻¹' {y}).encard : ℝ≥0∞)
  have hfib : ∀ y : Dat Z FP, (π ⁻¹' {y}).encard = (globSet G G' y).encard := by
    intro y
    have : Subtype.val '' (π ⁻¹' {y}) = globSet G G' y := by
      ext Λ
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : π x = y := hx
        exact hx' ▸ hπ x
      · intro hΛ
        have hΛG : Λ ∈ GS := (hGD Λ).1.2 ⟨y, hΛ⟩
        exact ⟨⟨Λ, hΛG⟩, hπu ⟨Λ, hΛG⟩ y hΛ, rfl⟩
    rw [← this]
    exact (Subtype.val_injective.injOn.encard_image).symm
  let φ : ∀ p, LocNG.Datum (FP p) → ℝ≥0∞ := fun p d => ((locSet G G' p d).encard : ℝ≥0∞)
  have hpt : ∀ y : Dat Z FP, (if (∀ p, p ∉ P → LocNG.Datum.Rel (d0 p) (y p)) ∧ {p | y p ≠ d0 p}.Finite then
      (((stabY F F' y).encard : ℝ≥0∞))⁻¹ * ∏ p ∈ P, φ p (y p) else 0) = g0 y := by
    intro y
    by_cases hc : (∀ p, p ∉ P → LocNG.Datum.Rel (d0 p) (y p)) ∧ {p | y p ≠ d0 p}.Finite
    · rw [if_pos hc, hstabYe]
      show _ = _ * _
      rw [hfib, GlobalTheory.T.globalLattices_count_eq_prod_localCounts_badPlaces D Z FP u u' F G F' G' P d0 hk hB hS y hc.1 hc.2]
    · rw [if_neg hc]
      have hemp : π ⁻¹' {y} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hc ((hGD x.1).2.2.1 y (hx ▸ hπ x))
      show 0 = _ * _
      rw [hemp, Set.encard_empty, ENat.toENNReal_zero, mul_zero]
  have hcls : ∀ (g : Γ) (y : Dat Z FP), g0 (sm g y) = g0 y := by
    intro g y
    have h1 : (MulAction.stabilizer Γ (sm g y) : Set Γ).encard = (MulAction.stabilizer Γ y : Set Γ).encard :=
      @encard_stab_smul Γ (Dat Z FP) _ actY g y
    have h2 : π ⁻¹' {sm g y} = (fun x => g • x) '' (π ⁻¹' {y}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · intro hx
        refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
        rw [hπeq, hx]
        exact @inv_smul_smul Γ (Dat Z FP) _ actY g y
      · rintro ⟨x', hx', rfl⟩
        rw [hπeq, hx']
    show _ * _ = _ * _
    rw [h1, h2, (MulAction.injective g).injOn.encard_image]
  have hrel : ∀ a b : Dat Z FP, GRel (Z := Z) (FP := FP) F F' a b ↔ (@MulAction.orbitRel Γ (Dat Z FP) _ actY) b a := by
    intro a b
    rw [hGR, @MulAction.orbitRel_apply Γ (Dat Z FP) _ actY]
    rfl

  have hφrel : ∀ p d d', LocNG.Datum.Rel d d' → φ p d = φ p d' := fun p d d' h =>
    locSet_encard_rel D Z FP u u' F G F' G' P d0 hk hB hS p d d' h
  have hφzero : ∀ p d, (¬ ∃ τ, LocNG.IsTermOver (FP p) d τ) → φ p d = 0 := by
    intro p d hd
    have hemp : locSet G G' p d = ∅ := by
      ext Λ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hΛ
      exact hd ⟨_, hΛ.1⟩
    show ((locSet G G' p d).encard : ℝ≥0∞) = 0
    rw [hemp, Set.encard_empty, ENat.toENNReal_zero]
  have hreg := GlobalTheory.T.tsum_rationalClasses_eq_prod_localSums D Z FP u u' F F' P d0 R V hV hB hM φ hφrel hφzero
  let e : Quot (GRel (Z := Z) (FP := FP) F F') ≃ @MulAction.orbitRel.Quotient Γ (Dat Z FP) _ actY :=
    Quot.congr (Equiv.refl _) (fun a b => (hrel a b).trans ⟨fun h => (@MulAction.orbitRel Γ (Dat Z FP) _ actY).symm' h, fun h => (@MulAction.orbitRel Γ (Dat Z FP) _ actY).symm' h⟩)
  have hq : ∑' o : Quot (GRel (Z := Z) (FP := FP) F F'), g0 o.out =
      ∑' o : @MulAction.orbitRel.Quotient Γ (Dat Z FP) _ actY, g0 o.out := by
    rw [← e.tsum_eq]
    congr 1
    funext o
    have he : e o = Quotient.mk (@MulAction.orbitRel Γ (Dat Z FP) _ actY) o.out := by
      conv_lhs => rw [← Quot.out_eq o]
      rfl
    have h2 : (@MulAction.orbitRel Γ (Dat Z FP) _ actY) (e o).out o.out := by
      rw [he]
      exact Quotient.mk_out (s := @MulAction.orbitRel Γ (Dat Z FP) _ actY) o.out
    rw [@MulAction.orbitRel_apply Γ (Dat Z FP) _ actY] at h2
    obtain ⟨g, hg⟩ := h2
    have hg' : sm g o.out = (e o).out := hg
    rw [← hg', hcls]
  refine hLHS.trans (htr.trans (horbit.trans ?_))
  calc _ = ∑' o : @MulAction.orbitRel.Quotient Γ (Dat Z FP) _ actY, g0 o.out := rfl
    _ = ∑' o : Quot (GRel (Z := Z) (FP := FP) F F'), g0 o.out := hq.symm
    _ = _ := tsum_congr fun o => (hpt o.out).symm
    _ = _ := hreg
end GlobalTheory.GlueCount
