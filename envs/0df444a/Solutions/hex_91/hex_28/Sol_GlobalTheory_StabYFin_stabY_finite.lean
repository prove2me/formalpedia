-- Prove2me | solution 1 for GlobalTheory.StabYFin.stabY_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:05.891941+00:00
-- url     : https://prove2.me/submissions/dd65d0aa-6bcc-4a18-80b7-f50cdf44eaaa

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteIsometriesFixingBothFramesStabilizingLatti
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpaces
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Definitions.hex_2f.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DetNeOfTotPos
import Definitions.hex_f0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalData
import Theorems.hex_c6.hex_ab.Thm_GlobalTheory_StabYFin_pos_compl
import Theorems.hex_3b.hex_37.Thm_GlobalTheory_StabYFin_baseChange_mem_perp_sup
import Theorems.hex_09.hex_66.Thm_GlobalTheory_StabYFin_span_top_of_mul
import Theorems.hex_70.hex_60.Thm_GlobalTheory_StabYFin_fg_of_int
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_63.hex_87.Thm_Formalism_L2_SG_GoodFamilyMass_lset_term
import Theorems.hex_b1.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locGlobIntE
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_85.hex_3c.Thm_GlobalTheory_StabFin_finite_of_fix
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
import Theorems.hex_73.hex_db.Thm_PI_VolStabS_HasDens_add
import Theorems.hex_f7.hex_d8.Thm_PI_VolStabS_TopoMuInv_smul_apply
import Theorems.hex_ce.hex_6f.Thm_PI_VolStabW_HasDens_add
import Theorems.hex_03.hex_9f.Thm_PI_VolStabW_TopoMuInv_smul_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
open GlobalTheory GlobalTheory.StabYFin
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
set_option maxHeartbeats 1000000
namespace GlobalTheory.StabYFin
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (u u' : D.what₂.Word) (F G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (d0 : Dat Z FP), 4 * D.R.rS + 7 ≤ D.R.k → BaseOK (Tu D u) (Tu D u') F F' P d0 → StdOff Z P F G F' G' → TotPos (Gval F F') → ∀ (Λ : LV D) (y : Dat Z FP), Λ ∈ Formalism.L2.SG.Pf.Cnt.GlueSet (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') (Formalism.L2.SG.Pf.Cnt.MMof D G.fl G') → Λ ∈ globSet G G' y → (stabY F F' y).Finite := by
  intro D Z FP u u' F G F' G' P d0 _hk hB _hS hTP Λ y _hGl hΛ
  have hBased : Based Z FP (Tu D u) (Tu D u') F F' := hB.1
  set U : Submodule D.host.E (VS D).V := Xplus F ⊔ Xplus F' with hUdef
  set W : Submodule D.host.E (VS D).V := orth (VS D) U with hWdef
  have hpos : ∀ x ∈ W, x ≠ 0 → 0 < Algebra.trace ℚ D.host.E ((VS D).hT x x) := pos_compl D u u' F F' hTP
  have memW : ∀ v, v ∈ W ↔ ∀ x ∈ U, (VS D).hT x v = 0 := fun v => by
    simp [hWdef, orth, Submodule.mem_iInf]

  have hdisj : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxW⟩
    by_contra hx0
    have := hpos x hxW hx0
    rw [(memW x).1 hxW x hxU] at this
    simp at this
  have hsup : U ⊔ W = ⊤ := by
    let b := Module.finBasis D.host.E U
    let φ : (VS D).V →ₗ[D.host.E] (Fin (Module.finrank D.host.E U) → D.host.E) :=
      LinearMap.pi fun i => (VS D).hT (b i : (VS D).V)
    have hker : LinearMap.ker φ ≤ W := by
      intro y hy
      rw [memW]
      intro x hx
      have hy' : ∀ i, (VS D).hT (b i : (VS D).V) y = 0 := fun i => congrFun (LinearMap.mem_ker.1 hy) i
      have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : (VS D).V) := by
        have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [hx', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hy' i, smul_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank D.host.E (LinearMap.range φ) ≤ Module.finrank D.host.E U := by
      refine (Submodule.finrank_le _).trans ?_
      simp
    have h3 := Submodule.finrank_mono hker
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hdisj, finrank_bot] at h4
    apply Submodule.eq_top_of_finrank_eq
    have h5 := Submodule.finrank_le (U ⊔ W)
    omega
  have hΛlat : Submodule.IsLattice D.host.E Λ := hΛ.1
  have hmul : ∀ v : (VS D).V, ∃ d : 𝓞 D.host.E, d ≠ 0 ∧ d • v ∈ Λ := fun v => by
    have hv : v ∈ Submodule.span D.host.E (Λ : Set (VS D).V) := by rw [hΛlat.span_eq_top]; trivial
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 D.host.E)) D.host.E _ v hv
    rw [Submodule.span_eq] at ht
    exact ⟨t, nonZeroDivisors.ne_zero t.2, ht⟩

  let ΛW : LV D := Λ ⊓ W.restrictScalars (𝓞 D.host.E)
  let ΛU : LV D := Λ ⊓ U.restrictScalars (𝓞 D.host.E)
  have hmul2 : ∀ v : (VS D).V, ∃ d : 𝓞 D.host.E, d ≠ 0 ∧ d • v ∈ ΛW ⊔ ΛU := by
    intro v
    have hv : v ∈ U ⊔ W := by rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨d1, hd1, ha1⟩ := hmul a
    obtain ⟨d2, hd2, hb2⟩ := hmul b
    refine ⟨d1 * d2, mul_ne_zero hd1 hd2, ?_⟩
    rw [smul_add]
    refine add_mem (Submodule.mem_sup_right ⟨?_, ?_⟩) (Submodule.mem_sup_left ⟨?_, ?_⟩)
    · rw [mul_comm, mul_smul]; exact Λ.smul_mem d2 ha1
    · exact U.smul_of_tower_mem _ ha
    · rw [mul_smul]; exact Λ.smul_mem d1 hb2
    · exact W.smul_of_tower_mem _ hb

  let Θs : Set (VS D).V := {w | ∃ hw : w ∈ W, ∀ p, (locH Z p).mkW (FP p).A.f
    ⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩ ∈ (y p).L}
  have hΛW : ∀ w ∈ Λ, w ∈ W → w ∈ Θs := by
    intro w hwΛ hw
    refine ⟨hw, fun p => ?_⟩
    refine ((Formalism.L2.SG.GoodFamilyMass.lset_term (hΛ.2 p).1).1 _).2 ?_
    exact ⟨⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩, Submodule.subset_span ⟨w, hwΛ, rfl⟩, rfl⟩
  have hint : ∀ w ∈ Θs, ∀ l ∈ Λ, l ∈ W → (VS D).hT l w ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
    rintro w ⟨hw, hwL⟩ l hlΛ hl
    have hlL := (hΛW l hlΛ hl).2
    refine DualityBasisChange.locGlobIntE D _ fun p => ?_
    have hf := baseChangeAt_form Z.M p (Z.hcj p) w l
    rw [brS] at hf
    rw [← hf, ← (Z.agree p).2.2.2.1]
    exact (((y p).hL.2.1 ⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩).1 (hwL p))
      ⟨baseChange₂ D p l, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p l hl⟩ (hlL p)
  let Θ : LV D := Submodule.span (𝓞 D.host.E) Θs

  have hΛ1fg : (ΛW ⊔ ΛU).FG := (hΛlat.fg.of_le inf_le_left).sup (hΛlat.fg.of_le inf_le_left)
  obtain ⟨s, hs⟩ := hΛ1fg
  have hsE : Submodule.span D.host.E (s : Set (VS D).V) = ⊤ := by
    rw [← Submodule.span_span_of_tower (𝓞 D.host.E) D.host.E, hs]
    exact span_top_of_mul _ hmul2
  have hΘfg : Θ.FG := by
    refine fg_of_int (VS D).hT (VS D).nondeg s hsE Θ fun w hwΘ l hl => ?_
    have hl1 : l ∈ ΛW ⊔ ΛU := hs ▸ Submodule.subset_span hl
    induction hwΘ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hl1
      rw [map_add, LinearMap.add_apply]
      refine add_mem (hint w hw a ha.1 ha.2) ?_
      rw [(memW w).1 hw.1 b hb.2]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul o a _ ha =>
      rw [← algebraMap_smul D.host.E o a, map_smul, smul_eq_mul]
      exact Submodule.mul_mem_mul (Submodule.mem_one.2 ⟨o, rfl⟩) ha |> fun h => by simpa using h

  let Λ₀ : LV D := Θ ⊔ ΛU
  have hΛ₀ : Submodule.IsLattice D.host.E Λ₀ := by
    refine ⟨hΘfg.sup (hΛlat.fg.of_le inf_le_left), span_top_of_mul _ fun v => ?_⟩
    obtain ⟨d, hd0, hd⟩ := hmul2 v
    have hle : ΛW ⊔ ΛU ≤ Λ₀ :=
      sup_le (fun x hx => Submodule.mem_sup_left (Submodule.subset_span (hΛW x hx.1 hx.2))) le_sup_right
    exact ⟨d, hd0, hle hd⟩
  refine (GlobalTheory.StabFin.finite_of_fix (VS D).hT U hpos Λ₀ hΛ₀).subset ?_
  rintro h ⟨hh, hm⟩

  have hfixU : ∀ x ∈ U, h x = x := by
    have key : ∀ {T0 : D.host.E} (G0 : LFlag (VS D) D.R.rS T0), (∀ a, h (frame G0 a) = frame G0 a) →
        Xplus G0 ≤ LinearMap.ker ((h : (VS D).V →ₗ[D.host.E] (VS D).V) - LinearMap.id) := by
      intro T0 G0 hG
      have he : ∀ i, h (G0.fl.e i) = G0.fl.e i := fun i => by
        have := hG (Fin.castSucc i)
        simpa [frame, FlagG.fvec] using this
      have hz : h G0.fl.z = G0.fl.z := by
        have := hG (Fin.last _)
        simpa [frame, FlagG.fvec] using this
      show Submodule.span D.host.E (Set.range G0.fl.e) ⊔ Submodule.span D.host.E {G0.fl.z} ≤ _
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        simp [he i]
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [hz]
    intro x hx
    have := (sup_le (key F hh.2.1) (key F' hh.2.2)) hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have hWiff : ∀ v, h v ∈ W ↔ v ∈ W := by
    intro v
    rw [memW, memW]
    refine forall₂_congr fun x hx => ?_
    conv_lhs => rw [← hfixU x hx]
    rw [hh.1 x v]
  have hΘiff : ∀ v, h v ∈ Θs ↔ v ∈ Θs := by
    intro v
    constructor
    · rintro ⟨hw', hL'⟩
      have hw := (hWiff v).1 hw'
      refine ⟨hw, fun p => ?_⟩
      obtain ⟨g', hE, hMv⟩ := hm p
      exact (hMv.1 ⟨baseChange₂ D p v, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p v hw⟩
        ⟨baseChange₂ D p (h v), baseChange_mem_perp_sup D Z FP _ _ F F' hBased p (h v) hw'⟩ (hE v).symm).2 (hL' p)
    · rintro ⟨hw, hL⟩
      have hw' := (hWiff v).2 hw
      refine ⟨hw', fun p => ?_⟩
      obtain ⟨g', hE, hMv⟩ := hm p
      exact (hMv.1 ⟨baseChange₂ D p v, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p v hw⟩
        ⟨baseChange₂ D p (h v), baseChange_mem_perp_sup D Z FP _ _ F F' hBased p (h v) hw'⟩ (hE v).symm).1 (hL p)
  have himg : (h : (VS D).V → (VS D).V) '' Θs = Θs := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hΘiff x).2 hx
    · intro hv
      refine ⟨h.symm v, (hΘiff _).1 ?_, h.apply_symm_apply v⟩
      rwa [h.apply_symm_apply]
  have hU' : Submodule.map ((h : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) ΛU = ΛU := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      show h x ∈ ΛU
      rw [hfixU x hx.2]
      exact hx
    · intro x hx
      exact ⟨x, hx, hfixU x hx.2⟩
  refine ⟨hh.1, hfixU, ?_⟩
  show Submodule.map ((h : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) (Θ ⊔ ΛU) = Θ ⊔ ΛU
  rw [Submodule.map_sup, hU', Submodule.map_span]
  congr 2
end GlobalTheory.StabYFin
