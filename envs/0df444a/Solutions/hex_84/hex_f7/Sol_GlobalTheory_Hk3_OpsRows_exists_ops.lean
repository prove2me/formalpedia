-- Prove2me | solution 1 for GlobalTheory.Hk3.OpsRows.exists_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:17:23.967702+00:00
-- url     : https://prove2.me/submissions/9fab5189-1d2e-4362-8ed3-a141a211c066

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatumStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabelStatement
import Definitions.hex_80.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspaces
import Theorems.hex_31.hex_d4.Thm_GlobalTheory_Hk3_OpsRows_sum_rt
import Theorems.hex_cb.hex_19.Thm_GlobalTheory_Hk3_OpsRows_opOf_rt
import Theorems.hex_9c.hex_70.Thm_GlobalTheory_Hk3_OpsRows_hk_single
import Theorems.hex_50.hex_27.Thm_GlobalTheory_Hk3_OpsRows_sphOp_rep
import Theorems.hex_0f.hex_7f.Thm_GlobalTheory_Hk3_OpsRows_rep_of_not
import Theorems.hex_49.hex_84.Thm_GlobalTheory_Hk3_OpsRows_dualLab_dualLab
import Theorems.hex_a2.hex_f6.Thm_GlobalTheory_Hk3_OpsRows_hk_comm
import Theorems.hex_30.hex_54.Thm_GlobalTheory_Hk3_OpsRows_mult_lev
import Theorems.hex_11.hex_76.Thm_GlobalTheory_Hk3_OpsRows_postOn_hk
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_Hk3_OpsRows_exists_lift
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5f.hex_dc.Thm_Formalism_IndefR_Mult_heckeLin_apply
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull
import Theorems.hex_5c.hex_f9.Thm_Formalism_IndefR_Mult_postOn_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LevOp_postOn_hk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_43.hex_23.Thm_GlobalTheory_SphLabelOps_dualLab_dualLab
import Theorems.hex_89.hex_0f.Thm_GlobalTheory_SphLabelOps_sphOp_rep
import Theorems.hex_1d.hex_5a.Thm_GlobalTheory_T_petersson_adjoint_heckeOperator_eq_dualLabel
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors
import Theorems.hex_b5.hex_8a.Thm_GlobalTheory_normalFamily_orthogonal_decomposition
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.OpsRows
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S}
namespace GlobalTheory.Hk3.OpsRows
theorem _root_.solution (J : Subgroup (GA D V)) (χ : GA D V → ℂ) (SF : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hθ : IsInfFam θ) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
    (hS : SchurMult θ M (J : Set (GA D V)) χ μ 𝓕) (H : HMod (MMap M)) (W : Submodule ℂ (MMap M)) (hH : H.Is W (ipM M μ 𝓕))
    (hW : W ≤ Mult θ M (J : Set (GA D V)) χ) (ok : Pl D.host.E → Prop)
    (hfull : ∀ P d B, Hecke₂ V (J : Set (GA D V)) χ SF P d B ↔ ok P ∧ SphOp V P d B)
    (hhyp : ∀ P, ok P → ∀ k ∈ hyp V P, k ∈ J ∧ χ k = 1)
    (hkeep : ∀ P, ok P → ∀ c, ∀ U ∈ W, postOn M (hk V P c) U ∈ W) :
    ∃ h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ H.H,
      (∀ P, ok P → ∀ c x, H.e (h P c x) = postOn M (hk V P c) (H.e x)) ∧ NormalFam ok h ∧
      (⨆ a, (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e) = ⊤ ∧
      (∀ a P, ok P → ∀ cc, ∀ x ∈ (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e, h P cc x = evC V P (a P) cc • x) ∧
      ∀ (a : Pl D.host.E → List ℤ → ℂ) x, (∀ P d, ok P → IsLab V P d → h P (Finsupp.single d 1) x = a P d • x) →
        x ∈ (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e := by
  obtain ⟨hi, hr, hip⟩ := hH
  have hmW : ∀ x, H.e x ∈ W := fun x => hr ▸ LinearMap.mem_range_self _ x
  have hex : ∀ P c, ∃ h : Module.End ℂ H.H, ok P → ∀ x, H.e (h x) = postOn M (hk V P c) (H.e x) := by
    intro P c
    by_cases hP : ok P
    · obtain ⟨h, hh⟩ := exists_lift H hi (postOn M (hk V P c)) fun x => hr ▸ hkeep P hP c _ (hmW x)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose h hh using hex
  have hfix : ∀ P, ok P → ∀ x v, ∀ k ∈ hyp V P, rt V k (H.e x v) = H.e x v := by
    intro P hP x v k hk
    funext g
    have := mult_lev (hW (hmW x)) v k (hhyp P hP k hk).1 g
    rwa [(hhyp P hP k hk).2, one_mul] at this
  have hlin : ∀ P, ok P → ∀ c, h P c = c.sum fun d z => z • h P (Finsupp.single d 1) := by
    intro P hP c
    ext x
    apply hi
    rw [hh P c hP, postOn_hk]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hh P _ hP]
  have hzero : ∀ P, ok P → ∀ d, ¬ IsLab V P d → h P (Finsupp.single d 1) = 0 := by
    intro P hP d hd
    ext x
    apply hi
    rw [hh P _ hP, hk_single, rep_of_not hd, LinearMap.zero_apply, map_zero]
    ext v g
    simp [postOn_apply, heckeLin_apply]
  have hcomm1 : ∀ P P', ok P → ok P' → ∀ d d', Commute (h P (Finsupp.single d 1)) (h P' (Finsupp.single d' 1)) := by
    intro P P' hP hP' d d'
    ext x
    apply hi
    simp only [Module.End.mul_apply, hh P _ hP, hh P' _ hP']
    ext1 v
    exact hk_comm V P P' d d' _ (hfix P hP x v)
  have hadj1 : ∀ P, ok P → ∀ d, LinearMap.adjoint (h P (Finsupp.single d 1)) = h P (Finsupp.single (dualLab d) 1) := by
    intro P hP d
    have hdd := ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.2.2.1 d).1
    by_cases hd : IsLab V P d
    · symm
      rw [LinearMap.eq_adjoint_iff]
      intro x y
      have e1 : ∀ d z, H.e (h P (Finsupp.single d 1) z) = heckeOn M (rep V P d) (H.e z) := fun d z => by
        rw [hh P _ hP, hk_single]; rfl
      rw [hip, hip, e1, e1]
      refine GlobalTheory.T.petersson_adjoint_heckeOperator_eq_dualLabel D V S θ M J χ SF μ 𝓕 hθ hμ h𝓕 hS P (dualLab d) _ _ ((hfull _ _ _).2 ⟨hP, sphOp_rep (hdd.1 hd)⟩)
        ((hfull _ _ _).2 ⟨hP, ?_⟩) _ (hW (hmW x)) _ (hW (hmW y)) (e1 _ x ▸ hW (hmW _)) (e1 _ y ▸ hW (hmW _))
      rw [dualLab_dualLab]
      exact sphOp_rep hd
    · rw [hzero P hP d hd, hzero P hP _ (fun h' => hd (hdd.2 h')), map_zero]
  have hin : ∀ (a : Pl D.host.E → List ℤ → ℂ) x, (∀ P d, ok P → IsLab V P d → h P (Finsupp.single d 1) x = a P d • x) →
      x ∈ (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e := by
    intro a x hx
    rw [Submodule.mem_comap, mem_partFull]
    refine ⟨hW (hmW x), fun P d B hB v => ?_⟩
    obtain ⟨hP, hB⟩ := (hfull _ _ _).1 hB
    have e1 := ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).1 d B hB).2 _ (rt V) _ (hfix P hP x v)
    rw [← LinearMap.sum_apply, sum_rt, opOf_rt] at e1
    have e2 := hh P (Finsupp.single d 1) hP x
    rw [hx P d hP ⟨B, hB⟩, map_smul] at e2
    rw [e1]
    exact (congrArg (fun U : MMap M => U v) e2).symm
  refine ⟨h, fun P hP c => hh P c hP, ⟨fun P P' hP hP' c c' => ?_, fun P hP c => ?_⟩, ?_, fun a P hP cc x hx => ?_, hin⟩
  · rw [hlin P hP c, hlin P' hP' c']
    exact Commute.sum_left _ _ _ fun d _ => Commute.sum_right _ _ _ fun d' _ =>
      ((hcomm1 P P' hP hP' d d').smul_left _).smul_right _
  · rw [hlin P hP c, hlin P hP (dualC _), dualC, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul]),
      Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearEquiv.map_smulₛₗ, hadj1 P hP]
    rfl
  · obtain ⟨h1, h2, -⟩ := GlobalTheory.normalFamily_orthogonal_decomposition
      (fun i : {P // ok P} × List ℤ => h i.1.1 (Finsupp.single i.2 1)) (fun i j => hcomm1 _ _ i.1.2 j.1.2 _ _)
      (fun i => ⟨(i.1, dualLab i.2), (hadj1 _ i.1.2 _).symm⟩)
    rw [eq_top_iff, ← h2]
    refine iSup_le fun x y hy => ?_
    classical
    refine Submodule.mem_iSup_of_mem (fun P d => if hP : ok P then x (⟨P, hP⟩, d) else 0) (hin _ y fun P d hP _ => ?_)
    rw [h1, Submodule.mem_iInf] at hy
    rw [dif_pos hP]
    exact Module.End.mem_eigenspace_iff.1 (hy (⟨P, hP⟩, d))
  · rw [Submodule.mem_comap, mem_partFull] at hx
    rw [hlin P hP cc, evC, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : IsLab V P d
    · rw [if_pos hd, LinearMap.smul_apply, mul_smul]
      congr 1
      apply hi
      rw [hh P _ hP, hk_single, map_smul]
      ext1 v
      exact hx.2 P d _ ((hfull _ _ _).2 ⟨hP, sphOp_rep hd⟩) v
    · rw [if_neg hd, hzero P hP d hd]
      simp
end GlobalTheory.Hk3.OpsRows
