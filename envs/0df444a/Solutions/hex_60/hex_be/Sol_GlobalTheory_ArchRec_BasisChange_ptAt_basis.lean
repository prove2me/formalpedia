-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.ptAt_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:03.993231+00:00
-- url     : https://prove2.me/submissions/1f5a39f5-fe91-4b6c-9314-b389309cd30e

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_6d.hex_0a.Thm_GlobalTheory_ArchRec_BasisChange_exists_equiv
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_ArchRec_BasisChange_unitary_mix
import Theorems.hex_47.hex_f9.Thm_GlobalTheory_ArchRec_BasisChange_cartan_of_frame
import Theorems.hex_5c.hex_c8.Thm_GlobalTheory_ArchRec_BasisChange_frame_eigen
import Theorems.hex_27.hex_f3.Thm_GlobalTheory_ArchRec_BasisChange_adapted_eq
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_ArchRec_BasisChange_cplxO_unitMap
import Theorems.hex_e9.hex_6f.Thm_GlobalTheory_ArchRec_BasisChange_aPlus_sum_dir
import Theorems.hex_de.hex_46.Thm_GlobalTheory_ArchRec_BasisChange_aPlus_smul_dir
import Theorems.hex_a4.hex_f1.Thm_GlobalTheory_ArchRec_BasisChange_aPlus_comm_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_69.hex_39.Thm_GlobalTheory_FockBasis_aPlus_smul_dir
import Theorems.hex_1d.hex_f5.Thm_GlobalTheory_FockBasis_aPlus_sum_dir
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_FockBasis_unitMap_mul
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_FockIndep_aPlus_add
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_FockIndep_aPlus_smul
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_FockIndep_aPlus_theta
import Theorems.hex_d1.hex_3c.Thm_GlobalTheory_FockIndep_cplxO_unitMap
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FockIndep_pure_X_mul
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_58.hex_cb.Thm_GlobalTheory_FockIndep_pure_one
import Theorems.hex_5e.hex_46.Thm_GlobalTheory_FockSubst_aPlus_add
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_FockSubst_aPlus_smul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_JointHarm_FMul_Jm_conj
import Theorems.hex_a9.hex_dc.Thm_GlobalTheory_JointHarm_FMul_Jm_mul_Jm
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_JointHarm_FMul_fockL_lsub_adj
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_JointHarm_FMul_lsub_X
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_JointHarm_FMul_lsub_mul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_JointHarm_FMul_lsub_one
import Theorems.hex_91.hex_bc.Thm_GlobalTheory_Ker_FockAlg_aPlus_add
import Theorems.hex_8d.hex_85.Thm_GlobalTheory_Ker_FockAlg_aPlus_smul
import Theorems.hex_fc.hex_fb.Thm_GlobalTheory_Ker_FockAlg_pure_X_mul
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_Ker_FockAlg_pure_mem
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_Ker_FockAlg_pure_one
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.BasisChange
open GlobalTheory.JointHarm.FMul (lsub lsub_X lsub_one lsub_mul fockL_lsub_adj Jm_mul_Jm Jm_conj)
open scoped Kronecker ComplexOrder
namespace GlobalTheory.ArchRec.BasisChange
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (τ : D.what₂.Tau), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (sS frS : Mn S.rank) (εS : Fin S.rank → Bool) (sT frT : Mn T.rank) (εT : Fin T.rank → Bool), IsFrameOf (gramAt D S τ) sS εS frS → IsFrameOf (gramAt D T τ) sT εT frT → ∀ BS BT, IsAdapted (gramAt D S τ) sS BS → IsAdapted (gramAt D T τ) sT BT → ∃ ς : LPol T.rank S.rank ≃ₗ[ℂ] LPol T.rank S.rank, Graded ς ∧ (∀ P Q, fockIp (ς P) (ς Q) = fockIp P Q) ∧ ∀ f, IsThetaFunO ψ S T f → ∀ P, ptAt ψ θ S T τ sS sT BS BT f P = ptAt ψ θ S T τ sS sT frS⁻¹ frT⁻¹ f (ς P) := by
  intro D ψ θ S T τ hψ hθ sS frS εS sT frT εT hfS hfT BS BT hBS hBT
  obtain ⟨uS, εS', rfl, huS, hsgS⟩ := adapted_eq hfS hBS
  obtain ⟨uT, εT', rfl, huT, hsgT⟩ := adapted_eq hfT hBT
  have hcS := cartan_of_frame hfS
  have hcT := cartan_of_frame hfT
  obtain ⟨hiS, heS⟩ := frame_eigen hfS
  obtain ⟨hiT, heT⟩ := frame_eigen hfT
  have hinv : uS⁻¹ = uSᴴ := Matrix.inv_eq_left_inv huS
  have hT1 : ∀ a a', ∑ i, uT a i * star (uT a' i) = if a = a' then 1 else 0 := by
    intro a a'
    have hTT : uT * uTᴴ = 1 := mul_eq_one_comm.mp huT
    have key := congrFun (congrFun hTT a) a'
    simpa [Matrix.mul_apply, Matrix.one_apply] using key
  have hS1 : ∀ b b', ∑ j, uS⁻¹ j b * star (uS⁻¹ j b') = if b = b' then 1 else 0 := by
    intro b b'
    rw [hinv]
    have hSS : uS * uSᴴ = 1 := mul_eq_one_comm.mp huS
    have key := congrFun (congrFun hSS b') b
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, star_star] at key ⊢
    rw [Finset.sum_congr rfl fun j _ => mul_comm (star (uS b j)) (uS b' j), key]
    rcases eq_or_ne b b' with h | h
    · subst h; simp
    · simp [h, h.symm]
  let N0 : Matrix (Fin T.rank × Fin S.rank) (Fin T.rank × Fin S.rank) ℂ :=
    Matrix.of fun w v => uT w.1 v.1 * uS⁻¹ v.2 w.2
  have hN0 : N0 * N0ᴴ = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [N0, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      star_mul']
    have e : ∀ i j, uT a i * uS⁻¹ j b * (star (uT a' i) * star (uS⁻¹ j b')) =
        (uT a i * star (uT a' i)) * (uS⁻¹ j b * star (uS⁻¹ j b')) := fun i j => by ring
    simp only [e]
    rw [← Finset.sum_mul_sum, hT1, hS1, Matrix.one_apply]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have he : ∀ w v, N0 w v ≠ 0 → (εT w.1 == εS w.2) = (εT' v.1 == εS' v.2) := by
    intro w v hwv
    simp only [N0, hinv, Matrix.of_apply, Matrix.conjTranspose_apply] at hwv
    have h1 : uT w.1 v.1 ≠ 0 := left_ne_zero_of_mul hwv
    have h2 : uS w.2 v.2 ≠ 0 := fun h0 => right_ne_zero_of_mul hwv (by rw [h0, star_zero])
    rw [hsgT _ _ h1, hsgS _ _ h2]
  have hN := unitary_mix hN0 (fun w => εT w.1 == εS w.2) (fun v => εT' v.1 == εS' v.2) he
  obtain ⟨ς, hgr, hip, hς⟩ := exists_equiv hN
  refine ⟨ς, hgr, hip, fun f hf P => ?_⟩
  have pls : ∀ (A A' : Fin T.rank × Fin S.rank → (WO S T → ℂ) → (WO S T → ℂ)),
      (∀ i g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (A i g)) →
      (∀ i g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (A' i g)) →
      (∀ i j g, IsThetaFunO ψ S T g → A i (A j g) = A j (A i g)) →
      (∀ i j g, IsThetaFunO ψ S T g → A' i (A' j g) = A' j (A' i g)) →
      (∀ i g g', IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' → A i (g + g') = A i g + A i g') →
      (∀ i g g', IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' → A' i (g + g') = A' i g + A' i g') →
      (∀ i (a : ℂ) g, IsThetaFunO ψ S T g → A i (a • g) = a • A i g) →
      (∀ i (a : ℂ) g, IsThetaFunO ψ S T g → A' i (a • g) = a • A' i g) →
      ∀ N : Matrix (Fin T.rank × Fin S.rank) (Fin T.rank × Fin S.rank) ℂ,
      (∀ v g, IsThetaFunO ψ S T g → A' v g = ∑ w, N w v • A w g) →
      ∀ Q, pureTensorL A' f Q = pureTensorL A f (lsub N Q) := by
    intro A A' hA hA' hc hc' Aadd Aadd' Asm Asm' N hN Q
    have hadd : ∀ g g', IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' → IsThetaFunO ψ S T (g + g') :=
      fun g g' hg hg' => GlobalTheory.OrientedHeis.theta_add hg hg'
    have hsm : ∀ (a : ℂ) g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (a • g) :=
      fun a g hg => GlobalTheory.OrientedHeis.theta_smul a hg
    have h0 : ∀ B : Fin T.rank × Fin S.rank → (WO S T → ℂ) → (WO S T → ℂ), ∀ a : ℂ,
        pureTensorL B f (MvPolynomial.C a) = a • f := by
      intro B a
      have e1 : MvPolynomial.C a = a • (1 : MvPolynomial (Fin T.rank × Fin S.rank) ℂ) := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [e1, map_smul, GlobalTheory.FockIndep.pure_one]
    induction Q using MvPolynomial.induction_on with
    | C a =>
      have e2 : lsub N (MvPolynomial.C a) = MvPolynomial.C a := by
        unfold lsub
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [e2, h0, h0]
    | add Q R hQ hR => rw [map_add, map_add, map_add, hQ, hR]
    | mul_X Q v hQ =>
      rw [mul_comm, GlobalTheory.FockIndep.pure_X_mul hadd hsm hA' hc' Aadd' Asm' hf, hQ,
        hN v _ (GlobalTheory.FockIndep.pure_mem hadd hsm hA hf _), map_mul, lsub_X, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, GlobalTheory.FockIndep.pure_X_mul hadd hsm hA hc Aadd Asm hf]
  rw [hς]
  unfold ptAt
  have a0 : ∀ (w : Fin T.rank × Fin S.rank) (g : WO S T → ℂ), IsThetaFunO ψ S T g → IsThetaFunO ψ S T
      (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) g) :=
    fun w g hg => GlobalTheory.FockIndep.aPlus_theta hψ hθ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) hg
  have c0 : ∀ (w w' : Fin T.rank × Fin S.rank) (g : WO S T → ℂ), IsThetaFunO ψ S T g →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2)
        (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w'.1 w'.2) g) =
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w'.1 w'.2)
        (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) g) :=
    fun w w' g hg => aPlus_comm_at hψ hθ τ hg hcS hcT _ _
  have d0 : ∀ (w : Fin T.rank × Fin S.rank) (g g' : WO S T → ℂ), IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) (g + g') =
        Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) g +
          Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) g' :=
    fun w g g' hg hg' => GlobalTheory.FockIndep.aPlus_add hψ hθ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) hg hg'
  have m0 : ∀ (w : Fin T.rank × Fin S.rank) (a : ℂ) (g : WO S T → ℂ), IsThetaFunO ψ S T g →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) (a • g) =
        a • Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) g :=
    fun w a g hg => GlobalTheory.FockIndep.aPlus_smul hψ hθ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ w.1 w.2) a hg
  have a1 : ∀ (w : Fin T.rank × Fin S.rank) (g : WO S T → ℂ), IsThetaFunO ψ S T g → IsThetaFunO ψ S T
      (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) g) :=
    fun w g hg => GlobalTheory.FockIndep.aPlus_theta hψ hθ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) hg
  have c1 : ∀ (w w' : Fin T.rank × Fin S.rank) (g : WO S T → ℂ), IsThetaFunO ψ S T g →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2)
        (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w'.1 w'.2) g) =
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w'.1 w'.2)
        (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) g) :=
    fun w w' g hg => aPlus_comm_at hψ hθ τ hg hcS hcT _ _
  have d1 : ∀ (w : Fin T.rank × Fin S.rank) (g g' : WO S T → ℂ), IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) (g + g') =
        Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) g +
          Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) g' :=
    fun w g g' hg hg' => GlobalTheory.FockIndep.aPlus_add hψ hθ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) hg hg'
  have m1 : ∀ (w : Fin T.rank × Fin S.rank) (a : ℂ) (g : WO S T → ℂ), IsThetaFunO ψ S T g →
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) (a • g) =
        a • Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) g :=
    fun w a g hg => GlobalTheory.FockIndep.aPlus_smul hψ hθ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) w.1 w.2) a hg
  refine pls (fun (k : Fin T.rank × Fin S.rank) =>
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ k.1 k.2))
    (fun (k : Fin T.rank × Fin S.rank) =>
      Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap (frS⁻¹ * uS) (frT⁻¹ * uT) k.1 k.2))
    a0 a1 c0 c1 d0 d1 m0 m1 _ ?_ P
  intro v g hg
  rw [GlobalTheory.FockBasis.unitMap_mul, aPlus_sum_dir hψ hθ τ hg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aPlus_sum_dir hψ hθ τ hg]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aPlus_smul_dir hψ hθ τ hg _ _ _ (cplxO_unitMap hiS heS heT a b)]
  simp only [Matrix.of_apply, N0]
end GlobalTheory.ArchRec.BasisChange
