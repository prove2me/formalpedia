-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.lattice_surjective_of_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:26:38.772153+00:00
-- url     : https://prove2.me/submissions/1c2e563f-8c8c-457f-af39-e58a854481c6

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_5e.hex_b9.Thm_Formalism_L2_SG_Pf_LatDict_mem_hermitianStandardLattice_iff_pairing_integral
import Theorems.hex_2f.hex_eb.Thm_Formalism_L2_SG_Pf_LatDict_prV_zu
import Theorems.hex_8f.hex_22.Thm_Formalism_L2_SG_Pf_LatDict_kset_iff
import Theorems.hex_35.hex_6e.Thm_Formalism_L2_SG_Pf_LatDict_int_iff
import Theorems.hex_39.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_crd_smul
import Theorems.hex_08.hex_03.Thm_Formalism_L2_SG_Pf_LatDict_Xsp_eq
import Theorems.hex_94.hex_5c.Thm_Formalism_L2_SG_Pf_LatDict_base_lattice_fixed_convex
import Theorems.hex_e7.hex_24.Thm_Formalism_L2_SG_Pf_LatDict_dlt_e
import Theorems.hex_79.hex_6a.Thm_Formalism_L2_SG_Pf_LatDict_dlt_f
import Theorems.hex_0d.hex_f2.Thm_Formalism_L2_SG_Pf_LatDict_delta_fix_anisotropic
import Theorems.hex_3d.hex_ae.Thm_Formalism_L2_SG_Pf_LatDict_gmap_symm_mem
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_SG_Pf_LatDict_gmap_gmap_symm
import Theorems.hex_60.hex_d3.Thm_Formalism_L2_SG_Pf_LatDict_latSpan_map
import Theorems.hex_b7.hex_80.Thm_Formalism_L2_SG_Pf_LatDict_latSpan_le_span
import Theorems.hex_19.hex_fd.Thm_Formalism_L2_SG_Pf_LatDict_prV_span_e
import Theorems.hex_e7.hex_32.Thm_Formalism_L2_SG_Pf_LatDict_prV_span_f
import Theorems.hex_b4.hex_ba.Thm_Formalism_L2_SG_Pf_LatDict_prV_of_perp
import Theorems.hex_46.hex_a1.Thm_Formalism_L2_SG_Pf_LatDict_uniform_mul
import Theorems.hex_26.hex_32.Thm_Formalism_L2_SG_Pf_LatDict_fg_of_smul_le
import Theorems.hex_5f.hex_ac.Thm_Formalism_L2_SG_Pf_LatDict_dltE_stab
import Theorems.hex_90.hex_7c.Thm_Formalism_L2_SG_Pf_LatDict_toV_osmul
import Theorems.hex_fd.hex_1b.Thm_Formalism_L2_SG_Pf_LatDict_hform_crd_mem
import Theorems.hex_f6.hex_68.Thm_Formalism_L2_SG_Pf_LatDict_hE_crd_zero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d1.hex_f5.Thm_Formalism_L2_SG_Closed_IsSplitRow_holds
import Theorems.hex_8c.hex_9a.Thm_Formalism_L2_SG_Pf_crd_add
import Theorems.hex_49.hex_6d.Thm_Formalism_L2_SG_Pf_crd_smul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution (hZ : LatDictZ.ZOrbit) : LatSurj X u := by
  intro Λ hrow
  obtain ⟨f', L, hff, hef0, hL0, hzL0, hΛs0⟩ := Formalism.L2.SG.Closed.IsSplitRow_holds D u (X.Fu u) Λ hrow
  rw [X.Fu_e] at hef0 hL0 hΛs0
  rw [X.flagZVector] at hzL0
  have hef := hef0
  have hL := hL0
  have hzL := hzL0
  have hΛs : Λ = latSpanS (fun a => aaD D a) X.eX ⊔ L ⊔ latSpanS (fun a => (aaD D a)⁻¹) f' := hΛs0
  have hz' : ∀ a, (VS D).hT (f' a) (X.zu u) = 0 := fun a => (hL _ hzL a).2
  set δ := dltE X hff hef with hδdef
  have hδ : δ ∈ stabF D (X.Fu u) := dltE_stab X u hff hef hz'
  have hδap : ∀ v, δ v = dlt X f' v := fun v => rfl
  set Λ2 := Formalism.HermitianLatticesTheory.gmap δ.symm Λ with hΛ2
  have hmem2 : ∀ y, y ∈ Λ2 ↔ δ y ∈ Λ := gmap_symm_mem δ Λ
  have hA : ∀ a ∈ latSpanS (fun a => aaD D a) X.eX, a ∈ Λ := fun a ha => by
    rw [hΛs]; exact Submodule.mem_sup_left (Submodule.mem_sup_left ha)
  have hLΛ : ∀ l ∈ L, l ∈ Λ := fun l hl => by
    rw [hΛs]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
  have hC : ∀ c ∈ latSpanS (fun a => (aaD D a)⁻¹) f', c ∈ Λ := fun c hc => by
    rw [hΛs]; exact Submodule.mem_sup_right hc
  have hA0 : ∀ a ∈ latSpanS (fun a => aaD D a) X.eX, a ∈ (VS D).L0 := fun a ha => by
    rw [X.Lam_split]; exact Submodule.mem_sup_left (Submodule.mem_sup_left ha)
  have hC0 : ∀ c ∈ latSpanS (fun a => (aaD D a)⁻¹) X.fY, c ∈ (VS D).L0 := fun c hc => by
    rw [X.Lam_split]; exact Submodule.mem_sup_right hc
  have hδe : ∀ b, δ.symm (X.eX b) = X.eX b := fun b => by
    rw [LinearEquiv.symm_apply_eq, hδap]; exact (dlt_e X b).symm
  have hδf : ∀ b, δ.symm (f' b) = X.fY b := fun b => by
    rw [LinearEquiv.symm_apply_eq, hδap]; exact (dlt_f X hef b).symm
  have hdec : ∀ y ∈ Λ2, ∃ a ∈ latSpanS (fun a => aaD D a) X.eX, ∃ l ∈ L,
      ∃ c ∈ latSpanS (fun a => (aaD D a)⁻¹) X.fY, y = a + δ.symm l + c := by
    intro y hy
    rw [hmem2, hΛs] at hy
    obtain ⟨y12, hy12, c, hc, he⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hy12
    refine ⟨δ.symm a, latSpan_map (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V) X.eX X.eX hδe _ ha, l, hl,
      δ.symm c, latSpan_map (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V) f' X.fY hδf _ hc, ?_⟩
    calc y = δ.symm (δ y) := (δ.symm_apply_apply y).symm
      _ = δ.symm (a + l + c) := by rw [he]
      _ = δ.symm a + δ.symm l + δ.symm c := by rw [map_add, map_add]
  have hprA : ∀ a ∈ latSpanS (fun a => aaD D a) X.eX, prV X a = 0 :=
    fun a ha => prV_span_e X (latSpan_le_span X.eX _ ha)
  have hprC : ∀ c ∈ latSpanS (fun a => (aaD D a)⁻¹) X.fY, prV X c = 0 :=
    fun c hc => prV_span_f X (latSpan_le_span X.fY _ hc)
  have hperpL : ∀ l ∈ L, prV X (δ.symm l) = δ.symm l := by
    intro l hl
    apply prV_of_perp X
    · intro b
      have h1 := dlt_isom X hff hef (X.eX b) (δ.symm l)
      rw [dlt_e, show dlt X f' (δ.symm l) = l from (hδap _).symm.trans (δ.apply_symm_apply l)] at h1
      rw [← h1]; exact (hL l hl b).1
    · intro b
      have h1 := dlt_isom X hff hef (X.fY b) (δ.symm l)
      rw [dlt_f X hef, show dlt X f' (δ.symm l) = l from (hδap _).symm.trans (δ.apply_symm_apply l)] at h1
      rw [← h1]; exact (hL l hl b).2
  have hsplit2 : ∀ y ∈ Λ2, prV X y ∈ Λ2 ∧ y - prV X y ∈ (VS D).L0 := by
    intro y hy
    obtain ⟨a, ha, l, hl, c, hc, rfl⟩ := hdec y hy
    have hp : prV X (a + δ.symm l + c) = δ.symm l := by
      rw [map_add, map_add, hprA a ha, hprC c hc, hperpL l hl, zero_add, add_zero]
    rw [hp]
    refine ⟨(hmem2 _).2 (by rw [δ.apply_symm_apply]; exact hLΛ l hl), ?_⟩
    rw [show a + δ.symm l + c - δ.symm l = a + c by abel]
    exact add_mem (hA0 a ha) (hC0 c hc)
  have hagree : ∀ y, prV X y = 0 → (y ∈ Λ2 ↔ y ∈ (VS D).L0) := by
    intro y hy0
    constructor
    · intro hy
      have := (hsplit2 y hy).2
      rwa [hy0, sub_zero] at this
    · intro hy
      rw [X.Lam_split] at hy
      obtain ⟨y12, hy12, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy12
      have hb0 : b = 0 := by
        have h1 := hy0
        rw [map_add, map_add, hprA a ha, prV_Lb X b hb, hprC c hc, zero_add, add_zero] at h1
        exact h1
      subst hb0
      rw [hmem2, add_zero, map_add]
      exact add_mem (hA _ (latSpan_map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) X.eX X.eX
          (fun b => by rw [LinearEquiv.coe_coe, hδap, dlt_e]) _ ha))
        (hC _ (latSpan_map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) X.fY f'
          (fun b => by rw [LinearEquiv.coe_coe, hδap, dlt_f X hef]) _ hc))
  have hδz : δ (X.zu u) = X.zu u := by rw [hδap]; exact delta_fix_anisotropic X u hz'
  have hz2 : X.zu u ∈ Λ2 := (hmem2 _).2 (by rw [hδz]; exact hLΛ _ hzL)
  have horth : ∀ c : D.host.E, c • X.zu u ∈ toO (VS D) (orth (VS D) (Xsp (lf D (X.Fu u)))) := by
    intro c
    simp only [toO, Submodule.restrictScalars_mem, orth, Submodule.mem_iInf, LinearMap.mem_ker, Xsp_eq]
    intro x hx
    rw [map_smul, ← prV_zu X u, hT_Xs_prV X hx, smul_zero]
  have hprimΛ : ∀ c : D.host.E, c • X.zu u ∈ Λ → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
    intro c hc
    have hconv := hrow.2.1.2.2.2
    refine hconv.2 c ?_
    rw [show (lf D (X.Fu u)).fl.z = X.zu u from X.flagZVector u]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hc, horth c⟩), horth c⟩
  have hprimL0 : ∀ c : D.host.E, c • X.zu u ∈ (VS D).L0 → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
    intro c hc
    refine (base_lattice_fixed_convex X u).2 c ?_
    rw [show (lf D (X.Fu u)).fl.z = X.zu u from X.flagZVector u]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hc, horth c⟩), horth c⟩
  have hΛlat := hrow.2.1.1
  have hlat : Submodule.IsLattice D.host.E Λ2 := by
    refine ⟨hΛlat.fg.map _, ?_⟩
    rw [hΛ2, Formalism.HermitianLatticesTheory.gmap, Submodule.map_coe, LinearMap.coe_restrictScalars]
    rw [show ((δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V) : (VS D).V → (VS D).V) '' (Λ : Set (VS D).V) =
      ((δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V) : (VS D).V → (VS D).V) '' (Λ : Set (VS D).V) from rfl,
      ← Submodule.map_span, hΛlat.span_eq_top, Submodule.map_top, LinearEquiv.range]
  have hUΛ : ∀ y, y ∈ Λ ↔ ∀ w ∈ Λ, (VS D).hT w y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro y
    conv_lhs => rw [← hrow.2.1.2.1]
    simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.restrictScalars_apply, Submodule.mem_one]
    rfl
  have hU2 : ∀ y, y ∈ Λ2 ↔ ∀ w ∈ Λ2, (VS D).hT w y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro y
    rw [hmem2, hUΛ]
    constructor
    · intro H w hw
      have := H (δ w) ((hmem2 w).1 hw)
      rwa [show (VS D).hT (δ w) (δ y) = (VS D).hT w y from hδ.1 w y] at this
    · intro H w' hw'
      have := H (δ.symm w') ((hmem2 _).2 (by rw [δ.apply_symm_apply]; exact hw'))
      rwa [← hδ.1 (δ.symm w') y, δ.apply_symm_apply] at this
  haveI := (VS D).standardTuple_isLattice
  obtain ⟨c1, hc1, hc1m⟩ := uniform_mul (B := (VS D).L0) hlat.fg
  haveI := hlat
  obtain ⟨c2, hc2, hc2m⟩ := uniform_mul (B := Λ2) (VS D).standardTuple_isLattice.fg
  let M : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E) :=
    { carrier := {v | toV X v ∈ Λ2}
      add_mem' := fun {a b} ha hb => by
        show toV X (a + b) ∈ Λ2
        rw [toV_add]; exact add_mem ha hb
      zero_mem' := by
        show toV X 0 ∈ Λ2
        have : toV X 0 = 0 := by simp [toV]
        rw [this]; exact zero_mem _
      smul_mem' := fun t v hv => by
        show toV X (t • v) ∈ Λ2
        rw [toV_osmul]; exact Λ2.smul_mem _ hv }
  have hMv : ∀ v, v ∈ M ↔ toV X v ∈ Λ2 := fun v => Iff.rfl
  have hMmem : ∀ y, y ∈ Λ2 ↔ X.crd y ∈ M := fun y => by rw [hMv, toV_crd]
  have hLv : ∀ v, v ∈ X.B.I.L ↔ toV X v ∈ (VS D).L0 := fun v => by rw [mem_hermitianStandardLattice_iff_pairing_integral, crd_toV]
  have hc1' : (ιO X).symm c1 ≠ 0 := fun h => hc1 ((ιO X).symm.injective (h.trans (map_zero _).symm))
  have hc2' : (ιO X).symm c2 ≠ 0 := fun h => hc2 ((ιO X).symm.injective (h.trans (map_zero _).symm))
  have hMfg : M.FG := by
    refine fg_of_smul_le X.B.I.L_fg ((ιO X).symm c1) hc1' fun v hv => ?_
    rw [hLv, toV_osmul, RingEquiv.apply_symm_apply]
    exact hc1m _ hv
  have hMspan : Submodule.span X.B.I.E (M : Set (Fin X.B.I.n → X.B.I.E)) = ⊤ := by
    rw [eq_top_iff, ← X.B.I.L_span, Submodule.span_le]
    intro w hw
    have hm : (ιO X).symm c2 • w ∈ M := by
      rw [hMv, toV_osmul, RingEquiv.apply_symm_apply]
      exact hc2m _ ((hLv w).1 hw)
    have hne : ((((ιO X).symm c2 : 𝓞 X.B.I.E)) : X.B.I.E) ≠ 0 := by exact_mod_cast hc2'
    have e : w = (((((ιO X).symm c2 : 𝓞 X.B.I.E)) : X.B.I.E))⁻¹ • ((ιO X).symm c2 • w) := by
      rw [← IsScalarTower.algebraMap_smul X.B.I.E ((ιO X).symm c2) w, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hm)
  have hMsd : PIW.AdelClassFin.SelfDual X.B.I.J M := by
    intro v
    rw [hMv, hU2]
    constructor
    · intro H y hy
      rw [← crd_toV X y, ← crd_toV X v, hform_crd_mem]
      exact H _ hy
    · intro H w hw
      have := H (X.crd w) ((hMmem w).1 hw)
      rwa [← crd_toV X v, hform_crd_mem] at this
  let s : Fin (D.R.rS + D.R.rS) → Fin X.B.I.n → X.B.I.E := Fin.append X.eR X.fR
  have hs_e : ∀ a, s (Fin.castAdd D.R.rS a) = X.eR a := fun a => Fin.append_left _ _ a
  have hs_f : ∀ a, s (Fin.natAdd D.R.rS a) = X.fR a := fun a => Fin.append_right _ _ a
  have hsV : ∀ i, prV X (toV X (s i)) = 0 := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [hs_e, HidaSetting.eR, toV_crd, prV_e]
    · rw [hs_f, HidaSetting.fR, toV_crd, prV_f]
  have hspanV : ∀ w ∈ Submodule.span X.B.I.E (Set.range s), prV X (toV X w) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hsV i
    | zero => have : toV X 0 = 0 := by simp [toV]
              rw [this, map_zero]
    | add x y _ _ hx hy => rw [toV_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [toV_smul, map_smul, hx, smul_zero]
  have hsz : ∀ a, LatDictZ.hE X.B.I (s a) (X.zR u) = 0 := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [hs_e]; exact hE_crd_zero X (X.zu_orth u a).1
    · rw [hs_f]; exact hE_crd_zero X (X.zu_orth u a).2
  have hsum_mem : ∀ v : (VS D).V, X.crd (v - prV X v) ∈ Submodule.span X.B.I.E (Set.range s) := by
    intro v
    rw [sub_prV_eq]
    have e1 : X.crd (∑ a, (VS D).hT (X.fY a) v • X.eX a + ∑ a, (VS D).hT (X.eX a) v • X.fY a) =
        ∑ a, X.ιE.symm ((VS D).hT (X.fY a) v) • X.eR a + ∑ a, X.ιE.symm ((VS D).hT (X.eX a) v) • X.fR a := by
      have h1 := map_sum (crdHom X) (fun a => (VS D).hT (X.fY a) v • X.eX a) Finset.univ
      have h2 := map_sum (crdHom X) (fun a => (VS D).hT (X.eX a) v • X.fY a) Finset.univ
      simp only [crdHom, AddMonoidHom.mk'_apply] at h1 h2
      rw [crd_add, h1, h2]
      simp only [crd_smul, HidaSetting.eR, HidaSetting.fR]
    rw [e1]
    refine add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs_e a⟩))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs_f a⟩))
  have hperp_s : ∀ (v : (VS D).V) (i : Fin (D.R.rS + D.R.rS)), LatDictZ.hE X.B.I (s i) (X.crd (prV X v)) = 0 := by
    intro v i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [hs_e]; exact hE_crd_zero X (hT_e_prV X a v)
    · rw [hs_f]; exact hE_crd_zero X (hT_f_prV X a v)
  have hdiff : ∀ v : (VS D).V, X.crd v - X.crd (v - prV X v) = X.crd (prV X v) := by
    intro v
    rw [sub_eq_iff_eq_add, ← crd_add]
    congr 1; abel
  have hsplitL : LatDictZ.SplitU X.B.I s X.B.I.L := by
    intro w hw
    have hv : toV X w ∈ (VS D).L0 := (hLv w).1 hw
    have hw' : w - X.crd (toV X w - prV X (toV X w)) = X.crd (prV X (toV X w)) := by
      rw [← hdiff, crd_toV]
    refine ⟨X.crd (toV X w - prV X (toV X w)), (mem_hermitianStandardLattice_iff_pairing_integral X _).1 (sub_mem hv (projection_preserves_lattice X _ hv)),
      hsum_mem _, fun i => ?_⟩
    rw [hw']
    exact hperp_s _ i
  have hsplitM : LatDictZ.SplitU X.B.I s M := by
    intro w hw
    have hv : toV X w ∈ Λ2 := hw
    have hw' : w - X.crd (toV X w - prV X (toV X w)) = X.crd (prV X (toV X w)) := by
      rw [← hdiff, crd_toV]
    refine ⟨X.crd (toV X w - prV X (toV X w)), (hMmem _).1 (sub_mem hv (hsplit2 _ hv).1),
      hsum_mem _, fun i => ?_⟩
    rw [hw']
    exact hperp_s _ i
  have hagreeC : ∀ w ∈ Submodule.span X.B.I.E (Set.range s), w ∈ X.B.I.L ↔ w ∈ M :=
    fun w hw => by rw [hLv, hMv]; exact (hagree _ (hspanV w hw)).symm
  have hzL' : X.zR u ∈ X.B.I.L := (mem_hermitianStandardLattice_iff_pairing_integral X _).1 (Lb_le X (X.zu_Lb u))
  have hzM : X.zR u ∈ M := (hMmem _).1 hz2
  have hprimL : LatDictZ.Prim X.B.I X.B.I.L (X.zR u) := by
    intro c hc
    have h1 : X.ιE c • X.zu u ∈ (VS D).L0 := by
      rw [mem_hermitianStandardLattice_iff_pairing_integral, crd_smul, RingEquiv.symm_apply_apply]; exact hc
    obtain ⟨o, ho⟩ := hprimL0 _ h1
    have h2 : X.ιE c ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := ⟨o, ho⟩
    rw [int_iff, RingEquiv.symm_apply_apply] at h2
    exact h2
  have hprimM : LatDictZ.Prim X.B.I M (X.zR u) := by
    intro c hc
    have h1 : X.ιE c • X.zu u ∈ Λ2 := by
      rw [hMmem, crd_smul, RingEquiv.symm_apply_apply]; exact hc
    rw [hmem2, map_smul, hδz] at h1
    obtain ⟨o, ho⟩ := hprimΛ _ h1
    have h2 : X.ιE c ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := ⟨o, ho⟩
    rw [int_iff, RingEquiv.symm_apply_apply] at h2
    exact h2
  obtain ⟨x, hxs, hxz, hxM⟩ := hZ X.B.I s (X.zR u) M hMfg hMspan hMsd hsz hagreeC hsplitL hsplitM hzL' hzM
    hprimL hprimM
  have hxfix : x ∈ Hfin X u := by
    show ∀ y ∈ fixSet X u, X.B.I.fmat x *ᵥ incl X.B.I y = incl X.B.I y
    rintro y ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hy)
    · have := hxs (Fin.castAdd _ a); rw [hs_e] at this; exact this
    · have := hxs (Fin.natAdd _ a); rw [hs_f] at this; exact this
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hxz
  refine ⟨⟨x, hxfix⟩, Λ2, ?_, δ, hδ, gmap_gmap_symm δ Λ⟩
  ext y
  show y ∈ Λ2 ↔ X.B.I.fmat ((x * X.xu u)⁻¹) *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf
  rw [_root_.mul_inv_rev, fmat_mul, ← mulVec_mulVec, kset_iff X (X.xu_K u), hMmem, ← hxM]
  rfl
end Formalism.L2.SG.Pf.LatDict
