-- Prove2me | solution 1 for GlobalTheory.IdemAdj.exists_idem_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:15.51858+00:00
-- url     : https://prove2.me/submissions/43970412-fb0e-4100-a2fe-d1640120bdb3

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfiniteStatement
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSemisimpleOfLocallyFiniteCompactGroupStatement
import Definitions.hex_90.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplementWithoutCommonIrreducibleTypesStatement
import Definitions.hex_87.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOrthogonalOfNoCommonIrreducibleTypesStatement
import Definitions.hex_6a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTypeClosurePreservedByArchCompactIntertwStatement
import Definitions.hex_3a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidal
import Theorems.hex_49.hex_84.Thm_GlobalTheory_IdemAdj_adj_of_isCompl
import Theorems.hex_ce.hex_9d.Thm_GlobalTheory_IdemAdj_idem_adj
import Theorems.hex_0d.hex_d0.Thm_GlobalTheory_IdemAdj_finiteDimensional_typeSub_fixed
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_41.hex_4f.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_finPart
import Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CuspRep_LocEx_isContRep_sub
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CuspRep_LocEx_orbSpan_stable
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_CuspRep_continuous_conjFin
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_GLIntegral_exists_isOpen_isCompact
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_88.hex_ff.Thm_GlobalTheory_IdemAdj_barKHom_surjective
import Theorems.hex_88.hex_0f.Thm_GlobalTheory_IdemAdj_cptOn_apply
import Theorems.hex_79.hex_29.Thm_GlobalTheory_IdemAdj_cptOn_val
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_dd.hex_18.Thm_GlobalTheory_LocGL_idem_eq_zero_iff
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_LocGL_idem_mem
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_LocGL_idem_of_mem
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_Published_AutFinGL_type_of_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_30.hex_ee.Thm_GlobalTheory_T_compactSpace_maximalCompact_unitary_infinite
import Theorems.hex_50.hex_ed.Thm_GlobalTheory_T_cuspidal_typeClosure_preserved_by_archCompact_intertwiner
import Theorems.hex_00.hex_85.Thm_GlobalTheory_T_exists_complement_without_common_irreducible_types
import Theorems.hex_b0.hex_bb.Thm_GlobalTheory_T_isCompl_orthogonal_of_no_common_irreducible_types
import Theorems.hex_8e.hex_66.Thm_GlobalTheory_T_isSemisimple_of_locallyFinite_compactGroup
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IdemAdj.cptOn_apply
attribute [local simp] GlobalTheory.IdemAdj.cptOn_val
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.IdemAdj
theorem _root_.solution : AutomorphicFormsFiniteGL → ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ)
    (π : CuspSub L a), ∃ P : Module.End ℂ π.V, P ≠ 0 ∧ P ∘ₗ P = P ∧ FiniteDimensional ℂ (LinearMap.range P) ∧
      ∀ s : Op L a → Op L a, (s = invTOp ∨ s = conjOp) → ∀ B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ,
        (∀ φ, (∀ ψ, B φ ψ = 0) → φ = 0) → (∀ ψ, (∀ φ, B φ ψ = 0) → ψ = 0) →
        (∀ k φ ψ, B (π.op (.fin k) φ) (π.op (s (.fin k)) ψ) = B φ ψ) →
        (∀ k φ ψ, B (π.op (.cpt k) φ) (π.op (s (.cpt k)) ψ) = B φ ψ) →
        (∀ X φ ψ, B (π.op (.lie X) φ) ψ + B φ (π.op (s (.lie X)) ψ) = 0) →
        ∃ P' : Module.End ℂ π.V, ∀ φ ψ, B (P φ) ψ = B φ (P' ψ) := by
  intro h L _ _ _ a π
  haveI := GlobalTheory.T.compactSpace_maximalCompact_unitary_infinite L a

  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  set φ₀ : π.V := ⟨φ, hφ⟩ with hφ₀
  have h0' : φ₀ ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  obtain ⟨U, hUo, hUc⟩ := GlobalTheory.GLIntegral.exists_isOpen_isCompact L a
  set K' : Subgroup (GL (Fin a) (Af L)) := U ⊓ LocEx.stab π.finPart φ₀ with hK'
  have hKo : IsOpen (K' : Set (GL (Fin a) (Af L))) := hUo.inter (π.isSmooth_finPart φ₀)
  have hKc : IsCompact (K' : Set (GL (Fin a) (Af L))) :=
    hUc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hKo) inf_le_left

  set O := LocEx.orbSpan φ with hO
  haveI : FiniteDimensional ℂ O := (π.cusp φ hφ).1.kfin
  set ρ₀ := sub (cptRep L a) O (LocEx.orbSpan_stable φ) with hρ₀
  have hρc : AutFin.IsContRep ρ₀ := LocEx.isContRep_sub _ _

  have hloc : ∀ v : π.V, ∃ U : Submodule ℂ π.V, v ∈ U ∧ FiniteDimensional ℂ U ∧
      (∀ k, ∀ u ∈ U, cptOn π k u ∈ U) ∧ ∀ (ℓ : Module.Dual ℂ π.V), ∀ u ∈ U, Continuous fun k => ℓ (cptOn π k u) := by
    intro v
    have hSV : LocEx.orbSpan v.1 ≤ π.V := Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact (π.op (.cpt k) v).2)
    haveI : FiniteDimensional ℂ (LocEx.orbSpan v.1) := (π.cusp v.1 v.2).1.kfin
    set Uv : Submodule ℂ π.V := (LocEx.orbSpan v.1).comap π.V.subtype
    refine ⟨Uv, Submodule.subset_span ⟨1, by simp⟩, ?_, fun k u hu => ?_, fun ℓ u hu => ?_⟩
    · exact FiniteDimensional.of_injective ((π.V.subtype ∘ₗ Uv.subtype).codRestrict (LocEx.orbSpan v.1)
        fun u => u.2) fun u u' e => Subtype.ext (Subtype.ext (by have e' := congrArg Subtype.val e; exact e'))
    · exact LocEx.orbSpan_stable v.1 k u.1 hu
    · have := LocEx.isContRep_sub (LocEx.orbSpan v.1) (LocEx.orbSpan_stable v.1)
        (ℓ ∘ₗ Submodule.inclusion hSV) ⟨u.1, hu⟩
      convert this using 2 with k
      rfl
  obtain ⟨hss, hfin, hsum⟩ := GlobalTheory.T.isSemisimple_of_locallyFinite_compactGroup (Kinf L a) π.V (cptOn π) hloc

  set X := typeSub π ρ₀ with hX
  have hφX : φ₀ ∈ X.toSubmodule := fun g =>
    AutFinGL.type_of_map ρ₀ O.subtype (fun _ _ => rfl) ⟨φ, Submodule.subset_span ⟨1, by simp⟩⟩ g
  have hclos : ∀ S₁ S₂ : Subrepresentation (cptOn π), IsAtom S₁ → S₂ ≤ X →
      Nonempty (S₁.toRepresentation.Equiv S₂.toRepresentation) → S₁ ≤ X := by
    rintro S₁ S₂ hS₁ hS₂ ⟨e⟩
    haveI := hfin S₁ hS₁
    haveI : FiniteDimensional ℂ S₂.toSubmodule := LinearEquiv.finiteDimensional e.toLinearEquiv
    obtain ⟨F, hF⟩ := LinearMap.exists_extend (S₁.toSubmodule.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap)
    have hFv : ∀ u (hu : u ∈ S₂.toSubmodule), F u = (e.symm ⟨u, hu⟩ : π.V) := fun u hu =>
      LinearMap.congr_fun hF ⟨u, hu⟩
    intro x hx
    have hx' : x = F (e ⟨x, hx⟩) := by
      rw [hFv _ (e ⟨x, hx⟩).2]
      simp
    rw [hx']
    refine GlobalTheory.T.cuspidal_typeClosure_preserved_by_archCompact_intertwiner L a π O ρ₀ S₂.toSubmodule inferInstance (fun k u hu => S₂.apply_mem_toSubmodule k hu) F
      (fun k u hu => ?_) _ (e ⟨x, hx⟩).2 (hS₂ (e ⟨x, hx⟩).2)
    rw [hFv _ (S₂.apply_mem_toSubmodule k hu), hFv _ hu]
    have := e.symm.toIntertwiningMap.isIntertwining' k
    exact congrArg Subtype.val (LinearMap.congr_fun this ⟨u, hu⟩)
  obtain ⟨Y, hXY, hnoiso, hT⟩ := GlobalTheory.T.exists_complement_without_common_irreducible_types (Kinf L a) π.V (cptOn π) hss hsum X hclos

  set e := LocGL.idem π.isSmooth_finPart hKc with he
  have hcomm : ∀ g k (v : π.V), π.finPart g (cptOn π k v) = cptOn π k (π.finPart g v) := fun g k v => by
    refine Subtype.ext ?_
    change (rt L a (finGL L a g) * rt L a (infGL L a (Unitary.toUnits k))) v.1 =
      (rt L a (infGL L a (Unitary.toUnits k)) * rt L a (finGL L a g)) v.1
    rw [← map_mul, ← map_mul, infGL_comm]
  have hfixS : ∀ k, ∀ v ∈ fixed π.finPart K', cptOn π k v ∈ fixed π.finPart K' := fun k v hv =>
    GlobalTheory.Parabolic.mem_fixed.2 fun u hu => by rw [hcomm, GlobalTheory.Parabolic.mem_fixed.1 hv u hu]
  have hkerS : ∀ k, ∀ v ∈ twKer π.finPart K' 1, cptOn π k v ∈ twKer π.finPart K' 1 := by
    intro k v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, w, rfl⟩ := hz
      exact Submodule.subset_span ⟨n, cptOn π k w, by rw [map_sub, map_smul, hcomm]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  have hee : ∀ v, e (e v) = e v := fun v => LocGL.idem_of_mem _ _ (LocGL.idem_mem _ _ v)
  have heq : ∀ k v, e (cptOn π k v) = cptOn π k (e v) := by
    intro k v
    have hd : v - e v ∈ twKer π.finPart K' 1 := by
      rw [← LocGL.idem_eq_zero_iff π.isSmooth_finPart hKc, map_sub, hee, sub_self]
    have hv : v = e v + (v - e v) := by abel
    conv_lhs => rw [hv, map_add, map_add]
    rw [LocGL.idem_of_mem _ _ (hfixS k _ (LocGL.idem_mem _ _ v)),
      (LocGL.idem_eq_zero_iff π.isSmooth_finPart hKc).2 (hkerS k _ hd), add_zero]
  obtain ⟨heX, heY⟩ := hT e heq

  set PT := X.toSubmodule.projection Y.toSubmodule hXY with hPT
  have hPTl : ∀ v ∈ X.toSubmodule, PT v = v := fun v hv => by
    rw [hPT]; exact Submodule.projection_apply_of_mem_left hXY hv
  have hPTr : ∀ v ∈ Y.toSubmodule, PT v = 0 := fun v hv => by
    rw [hPT]; exact Submodule.projection_apply_of_mem_right hXY hv
  have hPTm : ∀ v, PT v ∈ X.toSubmodule := fun v => by
    rw [hPT]; exact Submodule.projection_apply_mem hXY v
  have hPTs : ∀ v, PT v + Y.toSubmodule.projection X.toSubmodule hXY.symm v = v := fun v => by
    rw [hPT]; exact Submodule.projection_add_projection_eq_self hXY v
  have hPTe : ∀ v, PT (e v) = e (PT v) := by
    intro v
    have hv := hPTs v
    conv_lhs => rw [← hv, map_add, map_add]
    rw [hPTl _ (heX _ (hPTm v)), hPTr _ (heY _ (Submodule.projection_apply_mem hXY.symm v)), add_zero]
  have hPT2 : ∀ v, PT (PT v) = PT v := fun v => hPTl _ (hPTm v)
  refine ⟨e ∘ₗ PT, ?_, ?_, ?_, ?_⟩
  · intro hP
    have h1 : (e ∘ₗ PT) φ₀ = φ₀ := by
      change e (PT φ₀) = φ₀
      rw [hPTl _ hφX]
      exact LocGL.idem_of_mem _ _ (GlobalTheory.Parabolic.mem_fixed.2 fun u hu => hu.2)
    rw [hP] at h1
    exact h0' h1.symm
  · refine LinearMap.ext fun v => ?_
    change e (PT (e (PT v))) = e (PT v)
    rw [hPTe, hee, hPT2]
  · have hle : LinearMap.range (e ∘ₗ PT) ≤ X.toSubmodule ⊓ fixed π.finPart K' := by
      rintro _ ⟨v, rfl⟩
      exact ⟨heX _ (hPTm v), LocGL.idem_mem π.isSmooth_finPart hKc _⟩
    haveI := finiteDimensional_typeSub_fixed h π hρc hKo (ρ₀ := ρ₀)
    exact Submodule.finiteDimensional_of_le hle
  · intro s hs B hl hr hfinB hcptB _
    obtain ⟨σ, hσc, hσ⟩ : ∃ σ : GL (Fin a) (Af L) →* GL (Fin a) (Af L), Continuous σ ∧
        ∀ k, s (.fin k) = .fin (σ k) := by
      rcases hs with rfl | rfl
      · refine ⟨invT a (Af L), ?_, fun k => rfl⟩
        refine Units.continuous_iff.2 ⟨?_, ?_⟩
        · exact (Units.continuous_val.comp continuous_inv).matrix_transpose
        · exact Units.continuous_val.matrix_transpose
      · exact ⟨Matrix.GeneralLinearGroup.map (conjFin (IsCMField.complexConj L).toRingEquiv),
          Continuous.units_map _ (continuous_id.matrix_map (continuous_conjFin _)), fun k => rfl⟩
    have hsK : ∀ k, s (.cpt k) = .cpt (barKHom L a k) := by
      rcases hs with rfl | rfl <;> exact fun k => rfl
    have hBf : ∀ k φ ψ, B (π.finPart k φ) (π.finPart (σ k) ψ) = B φ ψ := fun k φ ψ => by
      have := hfinB k φ ψ
      rw [hσ] at this
      exact this
    have hBc : ∀ k φ ψ, B (cptOn π k φ) (cptOn π (barKHom L a k) ψ) = B φ ψ := fun k φ ψ => by
      have := hcptB k φ ψ
      rw [hsK] at this
      exact this
    have hKc' : IsCompact ((K'.map σ : Subgroup _) : Set (GL (Fin a) (Af L))) := by
      rw [Subgroup.coe_map]; exact hKc.image hσc
    have hC := GlobalTheory.T.isCompl_orthogonal_of_no_common_irreducible_types (Kinf L a) π.V (cptOn π) (barKHom L a) barKHom_surjective hfin hsum B hl hr hBc X Y hXY hnoiso
    refine ⟨(Submodule.projection _ _ hC) ∘ₗ LocGL.idem π.isSmooth_finPart hKc', fun φ ψ => ?_⟩
    change B (e (PT φ)) ψ = B φ (Submodule.projection _ _ hC (LocGL.idem π.isSmooth_finPart hKc' ψ))
    rw [idem_adj π.isSmooth_finPart σ hKc hKc' B hBf]
    rw [hPT]
    refine adj_of_isCompl B hXY hC (fun y hy x' hx' => ?_) (fun x hx y' hy' => ?_) φ _
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx'
      exact hx' y hy
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy'
      exact hy' x hx
end GlobalTheory.IdemAdj
