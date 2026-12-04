-- Prove2me | solution 1 for GlobalTheory.BadOrth.orth_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:44:56.444357+00:00
-- url     : https://prove2.me/submissions/5364f6be-dae3-4740-8a80-91add8462c7a

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_BadOrth_thetaInner_eq_zero_of_eigen
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_BadOrth_thetaInner_sum_sum
import Theorems.hex_a5.hex_56.Thm_GlobalTheory_BadOrth_finCosets
import Theorems.hex_db.hex_1f.Thm_GlobalTheory_BadOrth_separate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_PlaceModel_symplO_add_left
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c3.hex_28.Thm_GlobalTheory_SchrTheta_isTheta_placeModel
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BadOrth
open GlobalTheory.PlaceModel GlobalTheory.PlaceModelSum
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace GlobalTheory.BadOrth
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (Pf : Finset (Pl D.host.E)) (ea e : AE D) (f₀ : WO S T → ℂ) (Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsStdChar D ψ (-1) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsIdemSum ea Pf → IsSplitIdem D e → e * ea = e → IsThetaFunO ψ S T f₀ → IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f₀ → IsPlaceModel ψ (symplO S T) (heisO ψ S T) (cA D ea) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) 1 f₀ Tm → IsCovolOne (ratL T S) μ 𝓕 → ∀ Φ₁ Φ₂ : WO S T → ℂ, IsSBHalf (cA D ea) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) Φ₁ → IsSBHalf (cA D ea) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) Φ₂ → (∀ x x' : WO S T, (∀ a b, (e + cA D e) * x a b = (e + cA D e) * x' a b) → Φ₁ x ≠ 0 → Φ₂ x' ≠ 0 → False) → ∀ Ω : Module.End ℂ (WO S T → ℂ), (∀ g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (Ω g)) → (∀ y : WO S T, IsHalf e y → ∀ g, IsThetaFunO ψ S T g → Ω (heisO ψ S T y g) = heisO ψ S T y (Ω g)) → thetaIP μ 𝓕 (Tm Φ₁) (Ω (Tm Φ₂)) = 0 := by
  intro D ψ S T ΛS ΛT Pf ea e f₀ Tm μ 𝓕 hψ hS hT hIdem hsplit hee hf₀ hvac hTm hμ Φ₁ Φ₂ hΦ₁ hΦ₂ hdisj Ω hΩt hΩc
  set Λ := (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) with hΛ
  have hea : IsOrthSum ea := isOrthSum_of_isIdemSum hIdem
  have hcea : cA D ea * cA D ea = cA D ea := by rw [← map_mul, hea.idem]
  have hinf : infPart D (cA D ea) = 0 := hea.conj.infPart_eq
  have hce1 : cA D e * cA D e = cA D e := by rw [← map_mul, hsplit.1]
  have hecea : e * cA D ea = 0 := by rw [← hee, mul_assoc, hIdem.2, mul_zero]
  have hcecea : cA D ea * cA D e = cA D e := by rw [← map_mul, mul_comm, hee]
  have half' : ∀ {a : AE D} {u : WO S T}, IsHalf a u ↔ a • u = u := fun {a u} => (isHalf_iff S T).trans (mem_half S T)
  have hθ : ∀ Φ, IsSBHalf (cA D ea) Λ Φ → IsThetaFunO ψ S T (Tm Φ) := fun Φ hΦ =>
    GlobalTheory.SchrTheta.isTheta_placeModel D ψ hψ S T ΛS ΛT hS hT _ hcea hinf f₀ hf₀ Tm hTm Φ hΦ

  obtain ⟨hs₁, k₁, hk₁, hi₁, hl₁⟩ := hΦ₁
  obtain ⟨hs₂, k₂, hk₂, hi₂, hl₂⟩ := hΦ₂
  have hk : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  have hhalfU : ∀ (m : ℕ) {a : AE D} {u : WO S T}, u ∈ Λ → IsHalf a u → m • u ∈ Λ ∧ IsHalf a (m • u) :=
    fun m a u hu hue => ⟨AddSubgroup.nsmul_mem _ hu m, half'.2 (by rw [smul_comm, half'.1 hue])⟩
  have hinv₁ : ∀ u ∈ Λ, IsHalf (cA D ea) u → ∀ t, Φ₁ (t + (k₁ * k₂) • u) = Φ₁ t := fun u hu hue t => by
    rw [mul_smul]; exact hi₁ _ (hhalfU k₂ hu hue).1 (hhalfU k₂ hu hue).2 t
  have hinv₂ : ∀ u ∈ Λ, IsHalf (cA D ea) u → ∀ t, Φ₂ (t + (k₁ * k₂) • u) = Φ₂ t := fun u hu hue t => by
    rw [mul_comm, mul_smul]; exact hi₂ _ (hhalfU k₁ hu hue).1 (hhalfU k₁ hu hue).2 t
  have hsup₁ : ∀ t, Φ₁ t ≠ 0 → IsHalf (cA D ea) t ∧ (k₁ * k₂) • t ∈ Λ := fun t ht =>
    ⟨hs₁ t ht, by rw [mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ (hl₁ t ht) _⟩
  have hsup₂ : ∀ t, Φ₂ t ≠ 0 → IsHalf (cA D ea) t ∧ (k₁ * k₂) • t ∈ Λ := fun t ht =>
    ⟨hs₂ t ht, by rw [mul_smul]; exact AddSubgroup.nsmul_mem _ (hl₂ t ht) _⟩
  generalize k₁ * k₂ = k at hk hinv₁ hinv₂ hsup₁ hsup₂

  let L : AddSubgroup (WO S T) := AddSubgroup.map (nsmulAddMonoidHom k) (Λ ⊓ half S T (cA D e))
  have memL : ∀ u ∈ Λ, IsHalf (cA D e) u → k • u ∈ L := fun u hu hue =>
    AddSubgroup.mem_map.2 ⟨u, AddSubgroup.mem_inf.2 ⟨hu, (isHalf_iff S T).1 hue⟩, rfl⟩
  have memL' : ∀ x ∈ L, ∃ u ∈ Λ, IsHalf (cA D e) u ∧ x = k • u := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hx
    exact ⟨u, (AddSubgroup.mem_inf.1 hu).1, (isHalf_iff S T).2 (AddSubgroup.mem_inf.1 hu).2, rfl⟩
  have hceu : ∀ u ∈ Λ, cA D e • u ∈ Λ ∧ IsHalf (cA D e) (cA D e • u) := fun u hu =>
    ⟨idem_smul_latO hce1 hu, half'.2 (by rw [smul_smul, hce1])⟩
  obtain ⟨C, hCh, hC⟩ := finCosets D S T ΛS ΛT hS hT (cA D e) hce1 k hk
  let mkL : WO S T → WO S T ⧸ L := QuotientAddGroup.mk
  let Q : Finset (WO S T ⧸ L) := C.image mkL
  let P : (WO S T → ℂ) → (WO S T ⧸ L) → WO S T → ℂ := fun Φ q t =>
    if mkL (cA D e • t) = q then Φ t else 0

  have hcos : ∀ t, IsHalf (cA D ea) t → k • t ∈ Λ → ∃ c ∈ C, ∃ u ∈ Λ, IsHalf (cA D e) u ∧ cA D e • t = c + k • u :=
    fun t _ htk => hC _ (half'.2 (by rw [smul_smul, hce1])) (by rw [smul_comm]; exact idem_smul_latO hce1 htk)
  have hcover : ∀ Φ : WO S T → ℂ, (∀ t, Φ t ≠ 0 → IsHalf (cA D ea) t ∧ k • t ∈ Λ) → Φ = ∑ q ∈ Q, P Φ q := by
    intro Φ hsup
    funext t
    rw [Finset.sum_apply]
    by_cases h0 : Φ t = 0
    · rw [h0]; exact (Finset.sum_eq_zero fun q _ => by simp only [P, h0, ite_self]).symm
    · have hh := hcos t (hsup t h0).1 (hsup t h0).2
      obtain ⟨c, hc, u, hu, hh⟩ := hh
      obtain ⟨hue, htc⟩ := hh
      have hq : mkL (cA D e • t) = mkL c := by
        rw [htc]; refine QuotientAddGroup.eq.2 ?_
        have : -(c + k • u) + c = -(k • u) := by abel
        rw [this]
        exact neg_mem (memL u hu hue)
      rw [Finset.sum_eq_single_of_mem (mkL c) (Finset.mem_image_of_mem _ hc) fun q _ hq' => by
        simp only [P, hq, if_neg (Ne.symm hq')]]
      simp only [P, hq, if_true]
  have hSB : ∀ Φ : WO S T → ℂ, (∀ t, Φ t ≠ 0 → IsHalf (cA D ea) t ∧ k • t ∈ Λ) →
      (∀ u ∈ Λ, IsHalf (cA D ea) u → ∀ t, Φ (t + k • u) = Φ t) → ∀ q, IsSBHalf (cA D ea) Λ (P Φ q) := by
    intro Φ hsup hinv q
    have hne : ∀ t, P Φ q t ≠ 0 → Φ t ≠ 0 := fun t ht h0 => ht (by simp only [P, h0, ite_self])
    refine ⟨fun t ht => (hsup t (hne t ht)).1, k, hk, fun u hu hue t => ?_, fun t ht => (hsup t (hne t ht)).2⟩
    have hkey : mkL (cA D e • (t + k • u)) = mkL (cA D e • t) := by
      simp only [mkL]
      rw [smul_add, smul_comm, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2
        (memL _ (hceu u hu).1 (hceu u hu).2), add_zero]
    simp only [P, hkey, hinv u hu hue t]

  have hP₁ := hSB Φ₁ hsup₁ hinv₁
  have hP₂ := hSB Φ₂ hsup₂ hinv₂

  have hPne : ∀ Φ q t, P Φ q t ≠ 0 → mkL (cA D e • t) = q ∧ Φ t ≠ 0 := fun Φ q t h => by
    by_cases hq : mkL (cA D e • t) = q
    · refine ⟨hq, fun h0 => h ?_⟩
      simp only [P, hq, h0, if_true]
    · exact absurd (by simp only [P, hq, if_false]) h

  have hhalf_ce : ∀ t, IsHalf (cA D ea) t → (e + cA D e) • t = cA D e • t := fun t ht => by
    have h0 : e • t = 0 := by rw [← half'.1 ht, smul_smul, hecea, zero_smul]
    rw [add_smul, h0, zero_add]

  have hdisjP : ∀ q, P Φ₁ q = 0 ∨ P Φ₂ q = 0 := by
    intro q
    by_contra hne
    push_neg at hne
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne.1
    obtain ⟨t', ht'⟩ := Function.ne_iff.1 hne.2
    obtain ⟨hq1, h1⟩ := hPne Φ₁ q t ht
    obtain ⟨hq2, h2⟩ := hPne Φ₂ q t' ht'
    have hL : -(cA D e • t) + cA D e • t' ∈ L := QuotientAddGroup.eq.1 (hq1.trans hq2.symm)
    obtain ⟨w, hw, hwe, hwk⟩ := memL' _ hL
    have hwea : IsHalf (cA D ea) (-w) := half'.2 (by rw [smul_neg, ← half'.1 hwe, smul_smul, hcecea])
    have h2' : Φ₂ (t' + k • (-w)) ≠ 0 := by rw [hinv₂ _ (neg_mem hw) hwea]; exact h2
    have hw' : cA D e • (k • -w) = -(k • w) := by rw [smul_comm, smul_neg, half'.1 hwe, smul_neg]
    have hM : (e + cA D e) • t = (e + cA D e) • (t' + k • (-w)) := by
      rw [hhalf_ce t (hsup₁ t h1).1, hhalf_ce _ (hsup₂ _ h2').1, smul_add, hw', ← hwk]
      abel
    exact hdisj t (t' + k • (-w)) (fun a b => congrFun (congrFun hM a) b) h1 h2'

  have hmod : ∀ y, IsHalf e y → ∀ Φ, IsSBHalf (cA D ea) Λ Φ →
      Tm (fun t => ψ (symplO S T t y) * Φ t) = heisO ψ S T y (Tm Φ) := fun y hy Φ hΦ =>
    hTm.modul Φ hΦ y (by rw [cA_cA]; exact half'.2 (by rw [← half'.1 hy, smul_smul, mul_comm ea e, hee]))

  have heig : ∀ Φ q (c : WO S T), mkL c = q → ∀ y, IsHalf e y → (∀ u ∈ Λ, ψ (symplO S T (k • u) y) = 1) →
      (fun t => ψ (symplO S T t y) * P Φ q t) = ψ (symplO S T c y) • P Φ q := by
    intro Φ q c hc y hy hyL
    funext t
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hq : mkL (cA D e • t) = q
    · have hL : -(cA D e • t) + c ∈ L := QuotientAddGroup.eq.1 (hq.trans hc.symm)
      obtain ⟨w, hw, hwe, hwk⟩ := memL' _ hL
      have h1 : symplO S T t y = symplO S T (cA D e • t) y := by rw [symplO_smul S T, cA_cA, half'.1 hy]
      have h2 : cA D e • t = c + k • -w := by rw [smul_neg, ← hwk]; abel
      rw [h1, h2, symplO_add_left S T, AddChar.map_add_eq_mul, hyL _ (neg_mem hw), mul_one]
    · simp only [P, hq, if_false, mul_zero]

  have hsep : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ y, IsHalf e y ∧ ∃ a b : ℂ, ‖a‖ = 1 ∧ a ≠ b ∧
      (∀ Φ, (fun t => ψ (symplO S T t y) * P Φ q t) = a • P Φ q) ∧
      (∀ Φ, (fun t => ψ (symplO S T t y) * P Φ q' t) = b • P Φ q') := by
    intro q hq q' hq' hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hq'
    have hx : IsHalf (cA D e) (c - c') :=
      half'.2 (by rw [smul_sub, half'.1 (hCh c hc), half'.1 (hCh c' hc')])
    have hxL : ∀ u ∈ Λ, IsHalf (cA D e) u → c - c' ≠ k • u := fun u hu hue h => hne (QuotientAddGroup.eq.2 (by
      have : -c + c' = -(k • u) := by rw [← h]; abel
      rw [this]; exact neg_mem (memL u hu hue)))
    obtain ⟨y, hy, hyL, hyx⟩ := separate D ψ S T ΛS ΛT hψ hS hT e hsplit k hk (c - c') hx hxL
    refine ⟨y, hy, ψ (symplO S T c y), ψ (symplO S T c' y), hψ.1.2.1 _, fun hab => hyx ?_,
      fun Φ => heig Φ _ c rfl y hy hyL, fun Φ => heig Φ _ c' rfl y hy hyL⟩
    have h1 : ψ (symplO S T c y) = ψ (symplO S T (c - c') y) * ψ (symplO S T c' y) := by
      rw [← AddChar.map_add_eq_mul, ← symplO_add_left S T, sub_add_cancel]
    have hne0 : ψ (symplO S T c' y) ≠ 0 := fun h0 => by
      have := hψ.1.2.1 (symplO S T c' y)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact mul_right_cancel₀ hne0 (h1.symm.trans (hab.trans (one_mul _).symm))

  have eq1 : Tm Φ₁ = ∑ q ∈ Q, Tm (P Φ₁ q) := by
    conv_lhs => rw [hcover Φ₁ hsup₁]
    exact map_sum Tm _ _
  have eq2 : Ω (Tm Φ₂) = ∑ q ∈ Q, Ω (Tm (P Φ₂ q)) := by
    conv_lhs => rw [hcover Φ₂ hsup₂]
    rw [map_sum, map_sum]
  rw [eq1, eq2, thetaInner_sum_sum hψ hμ Q _ _ (fun q _ => hθ _ (hP₁ q)) (fun q _ => hΩt _ (hθ _ (hP₂ q)))]
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun q' hq' => ?_
  by_cases hqq : q = q'
  · subst hqq
    rcases hdisjP q with h | h
    · rw [h, map_zero]; simp [thetaIP]
    · rw [h, map_zero, map_zero]; simp [thetaIP]
  · obtain ⟨y, hy, a, b, ha, hab, h1, h2⟩ := hsep q hq q' hq' hqq
    refine thetaInner_eq_zero_of_eigen hψ hμ (hθ _ (hP₁ q)) (hΩt _ (hθ _ (hP₂ q'))) y ha hab ?_ ?_
    · rw [← hmod y hy _ (hP₁ q), h1 Φ₁, map_smul]
    · rw [← hΩc y hy _ (hθ _ (hP₂ q')), ← hmod y hy _ (hP₂ q'), h2 Φ₂, map_smul, map_smul]
end GlobalTheory.BadOrth
