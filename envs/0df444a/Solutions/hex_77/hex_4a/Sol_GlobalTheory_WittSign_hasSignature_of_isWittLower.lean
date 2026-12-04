-- Prove2me | solution 1 for GlobalTheory.WittSign.hasSignature_of_isWittLower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:31.117553+00:00
-- url     : https://prove2.me/submissions/e1b564b6-ec8c-4a3f-8d94-f82928939ea9

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Definitions.hex_91.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameExistsSignCompat
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignCompatibleNumberingOfWittTowerLower
import Theorems.hex_d0.hex_f3.Thm_GlobalTheory_WittSign_hasSignature_of_signCompat
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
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
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_99.Thm_Formalism_UG_P_sig_data
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_98.hex_39.Thm_GlobalTheory_FockCompare_tauE_star
import Theorems.hex_ef.hex_82.Thm_GlobalTheory_FrameComplement_gram_det_ne
import Theorems.hex_0f.hex_e2.Thm_GlobalTheory_FrameExists_exists_signFrame
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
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


section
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
namespace GlobalTheory.WittSign
open GlobalTheory.FrameComplement
private theorem hT_eq_sum_frame_repr {D : D7} (T : HSp D) (x y : T.V) :
    T.hT x y = ∑ j, ∑ j', star (T.frame.repr x j) * T.gram j j' * T.frame.repr y j' := by
  conv_lhs => rw [← T.frame.sum_repr x, ← T.frame.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Formalism.BasicNotions.HSpace.gram, starRingEnd_apply, RingHom.id_apply]
  ring
private theorem gram_tauE_frame_repr_eq_hT {D : D7} (T : HSp D) (τ : D.what₂.Tau) {κ κ' : Type} (w : κ → T.V) (w' : κ' → T.V) :
    (Matrix.of fun j k => tauE D τ (T.frame.repr (w k) j))ᴴ * gramAt D T τ *
      (Matrix.of fun j k => tauE D τ (T.frame.repr (w' k) j)) =
      Matrix.of fun k l => tauE D τ (T.hT (w k) (w' l)) := by
  ext k l
  rw [Matrix.of_apply, hT_eq_sum_frame_repr]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, map_sum, map_mul,
    GlobalTheory.FockCompare.tauE_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp [gramAt, Matrix.map_apply]
private theorem exists_numbering_signCompat {n : ℕ} (ε : Fin n → Bool) :
    ∃ (p q : ℕ) (e : Fin p ⊕ Fin q ≃ Fin n), GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.SignCompat ε e := by
  refine ⟨Fintype.card {a // ε a = true}, Fintype.card {a // ¬ε a = true},
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun a => ε a = true), ?_⟩
  intro a
  rcases a with a | a
  · simpa using ((Fintype.equivFin {a // ε a = true}).symm a).2
  · simpa using ((Fintype.equivFin {a // ¬ε a = true}).symm a).2
private theorem star_mulVec_dotProduct_gram {n a b : Type} [Fintype n] [Fintype a] [Fintype b] (G : Matrix n n ℂ)
    (X : Matrix n a ℂ) (Y : Matrix n b ℂ) (x : a → ℂ) (y : b → ℂ) :
    star (X *ᵥ x) ⬝ᵥ (G *ᵥ (Y *ᵥ y)) = star x ⬝ᵥ ((Xᴴ * G * Y) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
private theorem re_star_dotProduct_self' {a : Type} [Fintype a] (x : a → ℂ) :
    (star x ⬝ᵥ x).re = ∑ j, Complex.normSq (x j) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem card_add_card_add_card_le_of_gram_frames {n : ℕ} {m₁ m₂ k : Type} [Fintype m₁] [Fintype m₂] [Fintype k]
    [DecidableEq m₁] [DecidableEq k]
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ = G) (A : Matrix (Fin n) m₁ ℂ) (C : Matrix (Fin n) m₂ ℂ)
    (N : Matrix (Fin n) k ℂ) (hA : Aᴴ * G * A = 1) (hAC : Aᴴ * G * C = 0) (hC : Cᴴ * G * C = 0)
    (hCi : ∀ x, C *ᵥ x = 0 → x = 0) (hN : Nᴴ * G * N = -1) :
    Fintype.card m₁ + Fintype.card m₂ + Fintype.card k ≤ n := by
  have hCA : Cᴴ * G * A = 0 := by
    have h := congrArg Matrix.conjTranspose hAC
    simpa [Matrix.conjTranspose_mul, hG, Matrix.mul_assoc] using h
  let f : ((m₁ → ℂ) × (m₂ → ℂ)) × (k → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    (A.mulVecLin.coprod C.mulVecLin).coprod N.mulVecLin
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨x, z⟩, y⟩ h0
    simp only [f, LinearMap.coprod_apply, Matrix.mulVecLin_apply] at h0
    have hu : A *ᵥ x + C *ᵥ z = -(N *ᵥ y) := eq_neg_of_add_eq_zero_left h0
    have e1 : star (A *ᵥ x + C *ᵥ z) ⬝ᵥ (G *ᵥ (A *ᵥ x + C *ᵥ z)) = star x ⬝ᵥ x := by
      simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, star_mulVec_dotProduct_gram, hA, hAC, hCA, hC,
        Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero]
    have e2 : star (-(N *ᵥ y)) ⬝ᵥ (G *ᵥ (-(N *ᵥ y))) = -(star y ⬝ᵥ y) := by
      simp only [star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_mulVec_dotProduct_gram, hN,
        Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hu, e2] at e1
    have r := congrArg Complex.re e1
    rw [Complex.neg_re, re_star_dotProduct_self', re_star_dotProduct_self'] at r
    have sx : 0 ≤ ∑ j, Complex.normSq (x j) := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have sy : 0 ≤ ∑ j, Complex.normSq (y j) := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hx0 : x = 0 := by
      have hs : ∑ j, Complex.normSq (x j) = 0 := by linarith
      funext j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hs j (Finset.mem_univ _))
    have hy0 : y = 0 := by
      have hs : ∑ j, Complex.normSq (y j) = 0 := by linarith
      funext j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hs j (Finset.mem_univ _))
    subst hx0 hy0
    have hz : C *ᵥ z = 0 := by simpa using h0
    rw [hCi z hz]
    rfl
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using this
private theorem submatrix_inl_gram_eq_one_and_inr_eq_neg_one {n : Type} [Fintype n] {p q : ℕ} (G : Matrix n n ℂ)
    (Q : Matrix n (Fin p ⊕ Fin q) ℂ) (hQ : Qᴴ * G * Q = Formalism.UG.Jpq p q) :
    (Q.submatrix id Sum.inl)ᴴ * G * Q.submatrix id Sum.inl = 1 ∧
      (Q.submatrix id Sum.inr)ᴴ * G * Q.submatrix id Sum.inr = -1 := by
  rw [Formalism.UG.P.Jpq_eq_diagonal] at hQ
  constructor
  · ext a b
    have h := congrFun (congrFun hQ (Sum.inl a)) (Sum.inl b)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id] at h ⊢
    rw [h]
    by_cases hab : a = b <;> simp [hab, Matrix.diagonal_apply, Matrix.one_apply]
  · ext a b
    have h := congrFun (congrFun hQ (Sum.inr a)) (Sum.inr b)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id] at h ⊢
    rw [h]
    by_cases hab : a = b <;> simp [hab, Matrix.diagonal_apply, Matrix.one_apply]
end GlobalTheory.WittSign
end

set_option autoImplicit false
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
open GlobalTheory GlobalTheory.WittSign
open GlobalTheory.FrameComplement
namespace GlobalTheory.WittSign
theorem _root_.solution {D : D7} {T T' : HSp D} {i : ℕ} (h : IsWittLower T T' i) (τ : D.what₂.Tau)
    {p q : ℕ} (hs : Formalism.UG.HasSignature (gramAt D T' τ) p q) :
    Formalism.UG.HasSignature (gramAt D T τ) (p + i) (q + i) := by
  obtain ⟨hrk, ι, hι, C, ⟨hCli, hCiso⟩, hFC⟩ := h
  have hι' : ∀ x y, T.hT (ι x) (ι y) = T'.hT x y := hι
  let c : Fin i → T.V := fun k => T.frame.equivFun.symm (fun j => C j k)
  have hrc : ∀ k j, T.frame.repr (c k) j = C j k := fun k j => by
    have h1 := congrFun (T.frame.equivFun.apply_symm_apply (fun j => C j k)) j
    rw [Module.Basis.equivFun_apply] at h1
    exact h1
  have hcc : ∀ k l, T.hT (c k) (c l) = 0 := by
    intro k l
    rw [hT_eq_sum_frame_repr]
    simp only [hrc]
    have h0 := congrFun (congrFun hCiso k) l
    rw [Matrix.zero_apply] at h0
    rw [← h0]
    simp only [Formalism.UG.cT, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  have hcu : ∀ a k, T.hT (ι (T'.frame a)) (c k) = 0 := by
    intro a k
    rw [hT_eq_sum_frame_repr]
    simp only [hrc]
    have h0 := congrFun (congrFun hFC a) k
    rw [Matrix.zero_apply] at h0
    rw [← h0]
    simp only [Formalism.UG.cT, frameMat, LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  let Qu : Matrix (Fin T.rank) (Fin T'.rank) ℂ :=
    Matrix.of fun j a => tauE D τ (T.frame.repr (ι (T'.frame a)) j)
  let Qc : Matrix (Fin T.rank) (Fin i) ℂ := Matrix.of fun j k => tauE D τ (T.frame.repr (c k) j)
  have hUU : Quᴴ * gramAt D T τ * Qu = gramAt D T' τ := by
    refine (gram_tauE_frame_repr_eq_hT T τ (fun a => ι (T'.frame a)) (fun a => ι (T'.frame a))).trans ?_
    ext a b
    simp [hι', gramAt, Formalism.BasicNotions.HSpace.gram]
  have hUC : Quᴴ * gramAt D T τ * Qc = 0 :=
    (gram_tauE_frame_repr_eq_hT T τ (fun a => ι (T'.frame a)) c).trans (by ext a k; simp [hcu])
  have hCC : Qcᴴ * gramAt D T τ * Qc = 0 := (gram_tauE_frame_repr_eq_hT T τ c c).trans (by ext k l; simp [hcc])
  have hGH : (gramAt D T τ)ᴴ = gramAt D T τ := by
    ext a b
    simp only [gramAt, Matrix.conjTranspose_apply, Matrix.map_apply, Formalism.BasicNotions.HSpace.gram]
    rw [Complex.star_def, ← GlobalTheory.FockCompare.tauE_star]
    congr 1
    exact T.herm.eq _ _
  have hdet : IsUnit (gramAt D T τ).det := by
    rw [isUnit_iff_ne_zero, show gramAt D T τ = (tauE D τ).mapMatrix T.gram from rfl, ← RingHom.map_det]
    exact (map_ne_zero _).mpr (GlobalTheory.FrameComplement.gram_det_ne T)
  obtain ⟨ε0, P0, hP0, hP0G⟩ := GlobalTheory.FrameExists.exists_signFrame (H := gramAt D T τ) hGH hdet
  obtain ⟨P', Q', e0, he0⟩ := exists_numbering_signCompat ε0
  have hGs : Formalism.UG.HasSignature (gramAt D T τ) P' Q' := by
    rw [← hP0G]
    exact hasSignature_of_signCompat hP0 he0
  obtain ⟨hcard, Qf, hQf⟩ := Formalism.UG.P.sig_data _ _ _ hGs
  obtain ⟨hcard', R', hR'⟩ := Formalism.UG.P.sig_data _ _ _ hs
  have hQc : Qc = C.map (tauE D τ) := by
    ext j k
    simp [Qc, hrc]
  have hinj : ∀ x : Fin i → ℂ, Qc *ᵥ x = 0 → x = 0 := by
    have hCinj : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr hCli
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' C)
      (LinearMap.ker_eq_bot.mpr fun a b hab => hCinj (by simpa [Matrix.toLin'_apply] using hab))
    have hBC : LinearMap.toMatrix' g * C = 1 := by
      have h1 := congrArg LinearMap.toMatrix' hg
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h1
    intro x hx
    have h2 : ((LinearMap.toMatrix' g).map (tauE D τ) * Qc) *ᵥ x = x := by
      rw [hQc, ← Matrix.map_mul, hBC, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero] at h2
    exact h2.symm
  have hR := submatrix_inl_gram_eq_one_and_inr_eq_neg_one _ R' hR'
  have hF := submatrix_inl_gram_eq_one_and_inr_eq_neg_one _ Qf hQf
  have hA1 : (Qu * R'.submatrix id Sum.inl)ᴴ * gramAt D T τ * (Qu * R'.submatrix id Sum.inl) = 1 := by
    rw [Matrix.conjTranspose_mul, show (R'.submatrix id Sum.inl)ᴴ * Quᴴ * gramAt D T τ *
      (Qu * R'.submatrix id Sum.inl) = (R'.submatrix id Sum.inl)ᴴ * (Quᴴ * gramAt D T τ * Qu) *
      R'.submatrix id Sum.inl by simp only [Matrix.mul_assoc], hUU]
    exact hR.1
  have hAC1 : (Qu * R'.submatrix id Sum.inl)ᴴ * gramAt D T τ * Qc = 0 := by
    rw [Matrix.conjTranspose_mul, show (R'.submatrix id Sum.inl)ᴴ * Quᴴ * gramAt D T τ * Qc =
      (R'.submatrix id Sum.inl)ᴴ * (Quᴴ * gramAt D T τ * Qc) by simp only [Matrix.mul_assoc], hUC,
      Matrix.mul_zero]
  have hA2 : (Qu * R'.submatrix id Sum.inr)ᴴ * (-gramAt D T τ) * (Qu * R'.submatrix id Sum.inr) = 1 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.conjTranspose_mul, show (R'.submatrix id Sum.inr)ᴴ * Quᴴ *
      gramAt D T τ * (Qu * R'.submatrix id Sum.inr) = (R'.submatrix id Sum.inr)ᴴ *
      (Quᴴ * gramAt D T τ * Qu) * R'.submatrix id Sum.inr by simp only [Matrix.mul_assoc], hUU, hR.2, neg_neg]
  have hAC2 : (Qu * R'.submatrix id Sum.inr)ᴴ * (-gramAt D T τ) * Qc = 0 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.conjTranspose_mul, show (R'.submatrix id Sum.inr)ᴴ * Quᴴ *
      gramAt D T τ * Qc = (R'.submatrix id Sum.inr)ᴴ * (Quᴴ * gramAt D T τ * Qc) by
      simp only [Matrix.mul_assoc], hUC, Matrix.mul_zero, neg_zero]
  have hCC2 : Qcᴴ * (-gramAt D T τ) * Qc = 0 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hCC, neg_zero]
  have hN2 : (Qf.submatrix id Sum.inl)ᴴ * (-gramAt D T τ) * Qf.submatrix id Sum.inl = -1 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hF.1]
  have c1 := card_add_card_add_card_le_of_gram_frames (gramAt D T τ) hGH (Qu * R'.submatrix id Sum.inl) Qc (Qf.submatrix id Sum.inr)
    hA1 hAC1 hCC hinj hF.2
  have c2 := card_add_card_add_card_le_of_gram_frames (-gramAt D T τ) (by rw [Matrix.conjTranspose_neg, hGH])
    (Qu * R'.submatrix id Sum.inr) Qc (Qf.submatrix id Sum.inl) hA2 hAC2 hCC2 hinj hN2
  simp only [Fintype.card_fin] at c1 c2 hcard hcard'
  have hP : P' = p + i := by omega
  have hQ : Q' = q + i := by omega
  rw [hP, hQ] at hGs
  exact hGs
end GlobalTheory.WittSign
