-- Prove2me | solution 1 for GlobalTheory.Mem.OneTuple.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:07.359982+00:00
-- url     : https://prove2.me/submissions/f81bdcdb-b85f-46d1-bb53-abf3c70a4723

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_db.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialFrameMapsBoundedStatement
import Definitions.hex_2e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllTInclTTprod
import Definitions.hex_aa.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosIsQuotInt
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerEqThetaKO
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportGroupsCuspFormsWeilDataIsometryStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneTupleRowsCuspFormsIsometricThetaLifts
import Theorems.hex_a6.hex_f5.Thm_GlobalTheory_Mem_OneTuple_castG_rfl
import Theorems.hex_ac.hex_3b.Thm_GlobalTheory_Mem_OneTuple_isQuotInt_rescale
import Theorems.hex_19.hex_99.Thm_GlobalTheory_Mem_OneTuple_quot_transport
import Theorems.hex_35.hex_4a.Thm_GlobalTheory_Mem_OneTuple_multT_left
import Theorems.hex_c9.hex_e6.Thm_GlobalTheory_Mem_OneTuple_isQuotInt_const_mul
import Theorems.hex_9f.hex_10.Thm_GlobalTheory_Mem_OneTuple_isQuotInt_congr
import Theorems.hex_1d.hex_14.Thm_GlobalTheory_Mem_OneTuple_ipT_swap
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_Mem_OneTuple_ker_smul
import Theorems.hex_1e.hex_d3.Thm_GlobalTheory_Mem_OneTuple_thetaKO_left
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_03.Thm_GlobalTheory_HilbertModel_coe_equivSub
import Theorems.hex_ec.hex_d5.Thm_GlobalTheory_HilbertModel_e_equivSub_symm
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_0b.Thm_GlobalTheory_Mem_OrientedKer_ker_eq_thetaKO
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
attribute [local simp] GlobalTheory.HilbertModel.coe_equivSub
attribute [local simp] GlobalTheory.HilbertModel.e_equivSub_symm
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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


attribute [local simp] GlobalTheory.Mem.OneTuple.castG_rfl

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.OneTuple
variable {D : D7}
namespace GlobalTheory.Mem.OneTuple
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) {θ : InfF D} (hθ : IsInfFam θ) {ψ : AddChar (AF D.host.F) ℂ}
    (Wf : WeilFun D ψ) {V V' W W' : HSp D} (hV : V = V') {κ : GA D W ≃* GA D W'} (hκ : Moves W W' κ) (hW' : W'.SigOK)
    (hrk : V'.rank < W'.rank) {χS χT : IdC D} (hS : IsHC D χS) (hT : IsHC D χT)
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hom : IsWeilDatumO ψ V W χS χT om)
    {SV SW : D.what₂.Tau → SPar} (MV : DSModel V SV) (MW : DSModel W SW) (JV : Set (GA D V)) (χV : GA D V → ℂ)
    (JW : Set (GA D W)) (χW : GA D W → ℂ) (CCs : Submodule ℂ (SmT MW →ₗ[ℂ] (GA D W → ℂ)))
    (hCC : CCs ≤ MultT θ MW JW χW) {νW : Measure (GA D W)} {𝓕W : Set (GA D W)} (hqW : IsQuot W νW 𝓕W)
    {νV : Measure (GA D V)} {𝓕V : Set (GA D V)} (hqV : IsQuot V νV 𝓕V)
    {pt : PolF D W.rank V.rank → (WO V W → ℂ)} (hpt : ∀ P, IsThetaFunO ψ V W (pt P))
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT MW →ₗ[ℂ] SmT MV} {io : CCs →ₗ[ℂ] MultT θ MV JV χV}
    (hio : Lift.IsIo νW 𝓕W (thetaKO om) pt It CCs (MultT θ MV JV χV) io)
    (φ : PolF D W.rank V.rank) (hφ : pt φ ≠ 0) (d : MV.Vec) (hd : ∀ τ, ‖(d τ : MV.H τ)‖ = 1) (d' : MW.Vec)
    (h1 : ellT MV (fun τ => (d τ : MV.H τ)) (inclT MV (It φ (PiTensorProduct.tprod ℂ d'))) = 1)
    {NV NW : Type} [NormedAddCommGroup NV] [InnerProductSpace ℂ NV] [NormedAddCommGroup NW] [InnerProductSpace ℂ NW]
    (ioN : NW →ₗ[ℂ] NV) (eV : NV →ₗ[ℂ] MultT θ MV JV χV) (eW : NW →ₗ[ℂ] CCs) {cV : ℝ} (hcV : 0 < cV)
    (hioN : ∀ x y, ⟪x, ioN y⟫_ℂ = (cV : ℂ) * ipT MV νV 𝓕V (io (eW y)).1 (eV x).1)
    (rowV : NV →ₗ[ℂ] CuspS θ V') (rowW : NW →ₗ[ℂ] CuspS θ W') {sV rV sW kV kW : ℝ} (hsV : 0 < sV) (hrV : 0 < rV)
    (hsW : 0 < sW) (hkV : 0 < kV) (hkW : 0 < kW)
    (hrowV : ∀ x g, (rowV x).1 g = (sV : ℂ) * (eV x).1 (PiTensorProduct.tprod ℂ d) ((castG hV).symm g))
    (hpairV : ∀ X ∈ MultT θ MV JV χV, ∀ (v : SmT MV) (x : NV),
      GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' rV
        (fun g => star (X v ((castG hV).symm g)) * (eV x).1 (PiTensorProduct.tprod ℂ d) ((castG hV).symm g))
        (ipT MV νV 𝓕V (eV x).1 X * star (ellT MV (fun τ => (d τ : MV.H τ)) (inclT MV v))))
    (hrowW : ∀ y h, (rowW y).1 h = (sW : ℂ) * ((eW y).1 : SmT MW →ₗ[ℂ] (GA D W → ℂ)) (PiTensorProduct.tprod ℂ d') (κ.symm h)) :
    ∃ Φ : ThS ψ W' V', Φ ≠ 0 ∧ ∀ y : NW, ∃ L : GA D V' → ℂ,
      (∀ g, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt W' kW (fun h => Wf.ker W' V' χT χS Φ h g * (rowW y).1 h) (L g)) ∧
      ∀ x : NV, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' kV (fun g => star (L g) * (rowV x).1 g) (inner ℂ (ioN y) x) := by
  subst hV
  obtain ⟨rW, hrW, hRW⟩ := quot_transport hκ hW' hqW
  obtain ⟨om', hom', hmv⟩ := hκ.2.2.2.2 ψ V χS χT om hom
  obtain ⟨f', hf', hf'0, hf'eq⟩ := hmv (pt φ) (hpt φ)
  obtain ⟨Φ0, hΦ0, hker⟩ := GlobalTheory.Mem.OrientedKer.ker_eq_thetaKO D ψ hom'.std Wf V W' χS χT hrk ⟨hrk.ne', hT, hS, hom'.resT, hom'.resS⟩ om' hom' f' hf'
  set a : ℝ := cV * rV * rW / (kV * kW * sV * sW) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨(a : ℂ) • Φ0, smul_ne_zero (by exact_mod_cast ha0.ne') (hΦ0 (hf'0 hφ)), fun y => ?_⟩
  have hFm : ((eW y : CCs) : SmT MW →ₗ[ℂ] (GA D W → ℂ)) ∈ MultT θ MW JW χW := hCC (eW y).2
  refine ⟨fun g => (((kW / rW) * a * sW : ℝ) : ℂ) * ((io (eW y)).1 : SmT MV →ₗ[ℂ] (GA D V → ℂ)) (It φ (PiTensorProduct.tprod ℂ d')) g,
    fun g => ?_, fun x => ?_⟩
  · have hinv : ∀ γ ∈ GQ W, ∀ h, (fun h => thetaKO om g h (pt φ) * ((eW y : CCs) : SmT MW →ₗ[ℂ] (GA D W → ℂ)) (PiTensorProduct.tprod ℂ d') h) (γ * h) =
        (fun h => thetaKO om g h (pt φ) * ((eW y : CCs) : SmT MW →ₗ[ℂ] (GA D W → ℂ)) (PiTensorProduct.tprod ℂ d') h) h := by
      intro γ hγ h
      simp only [thetaKO_left hom (hpt φ) γ hγ g h, multT_left hFm _ γ hγ h]
    have hq := hRW _ hinv (hio.integ (eW y) φ (PiTensorProduct.tprod ℂ d') g)
    have hval := hio.eq (eW y) φ (PiTensorProduct.tprod ℂ d') g
    unfold Lift.liftInt at hval
    rw [hval] at hq
    have h2 := isQuotInt_const_mul ((a * sW : ℝ) : ℂ) (isQuotInt_rescale hrW.ne' kW hq)
    refine isQuotInt_congr (funext fun h => ?_) ?_ h2
    · rw [ker_smul, hker, hrowW, ← hf'eq g (κ.symm h), MulEquiv.apply_symm_apply]
      push_cast
      ring
    · push_cast
      ring
  · have hX := (io (eW y)).2
    have h3 := isQuotInt_const_mul ((((kW / rW) * a * sW : ℝ) : ℂ) * sV)
      (isQuotInt_rescale hrV.ne' kV (hpairV _ hX (It φ (PiTensorProduct.tprod ℂ d')) x))
    refine isQuotInt_congr (funext fun g => ?_) ?_ h3
    · rw [hrowV]
      simp only [castG_rfl, MulEquiv.refl_symm, MulEquiv.refl_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    · rw [h1, star_one, mul_one, ← inner_conj_symm, hioN,
        ipT_swap hP hθ MV JV χV hqV d hd (eV x).2 hX]
      have hnum : (kW / rW) * a * sW * sV * (kV / rV) = cV := by
        rw [ha]; field_simp
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← hnum]
      push_cast
      ring
end GlobalTheory.Mem.OneTuple
