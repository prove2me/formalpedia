-- Prove2me | solution 1 for GlobalTheory.FrameComplement.exists_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:20.416148+00:00
-- url     : https://prove2.me/submissions/2d46f654-9c52-4247-b128-116d26bf2316

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_FrameComplement_hasSignature_of_frame
import Theorems.hex_ef.hex_82.Thm_GlobalTheory_FrameComplement_gram_det_ne
import Theorems.hex_28.hex_71.Thm_GlobalTheory_FrameComplement_exists_basis
import Theorems.hex_b1.hex_e6.Thm_GlobalTheory_FrameComplement_det_gram_basis
import Theorems.hex_b4.hex_f1.Thm_Formalism_BasicNotions_gram_family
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
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_33.hex_16.Thm_GlobalTheory_Inertia_exists_congr_iff_posIndex_eq
import Theorems.hex_7c.hex_38.Thm_GlobalTheory_Inertia_negIndex_congr
import Theorems.hex_39.hex_ee.Thm_GlobalTheory_Inertia_negIndex_diagonal
import Theorems.hex_5e.hex_f3.Thm_GlobalTheory_Inertia_negIndex_fromBlocks
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_64.hex_85.Thm_GlobalTheory_Inertia_negIndex_submatrix_equiv
import Theorems.hex_29.hex_65.Thm_GlobalTheory_Inertia_posIndex_add_negIndex
import Theorems.hex_cd.hex_5b.Thm_GlobalTheory_Inertia_posIndex_congr
import Theorems.hex_2a.hex_76.Thm_GlobalTheory_Inertia_posIndex_diagonal
import Theorems.hex_af.hex_06.Thm_GlobalTheory_Inertia_posIndex_fromBlocks
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_Inertia_posIndex_submatrix_equiv
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameComplement
private theorem cT_sig_eq_conjTranspose {m k : Type} (M : Matrix m k ℂ) :
    Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by
  ext i j
  simp [Formalism.UG.cT, Matrix.conjTranspose_apply]
private theorem conjTranspose_submatrix_mul_mul_submatrix {R k l m : Type} [CommRing R] [StarRing R] [Fintype k]
    (B : Matrix k l R) (M : Matrix k k R) (f : m → l) :
    (B.submatrix id f)ᴴ * M * B.submatrix id f = (Bᴴ * M * B).submatrix f f := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
private theorem Jpq_det_ne_zero (p q : ℕ) : (Formalism.UG.Jpq p q).det ≠ 0 := by
  unfold Formalism.UG.Jpq
  rw [Matrix.det_fromBlocks_zero₂₁]
  simp [Matrix.det_neg]
section
variable {E : Type} [Field E] [NumberField E] [StarRing E]
private theorem exists_det_ne_zero_gram_basis_eq_conj_gram (S : Formalism.BasicNotions.HSpace E) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : Module.Basis κ E S.V) (e : Fin S.rank ≃ κ) :
    ∃ P : Matrix (Fin S.rank) (Fin S.rank) E, P.det ≠ 0 ∧
      (Matrix.of fun i j => S.hT (w i) (w j)).submatrix e e = Pᴴ * S.gram * P := by
  classical
  refine ⟨(S.frame.toMatrix w).submatrix id e, ?_, ?_⟩
  · have h1 : (S.frame.toMatrix w).submatrix id e * (w.toMatrix S.frame).submatrix e id = 1 := by
      rw [Matrix.submatrix_mul_equiv, S.frame.toMatrix_mul_toMatrix_flip w, Matrix.submatrix_id_id]
    intro h0
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  · have hN : (Matrix.of fun a i => S.frame.repr (w i) a) = S.frame.toMatrix w := by
      ext a i
      simp [Module.Basis.toMatrix_apply]
    rw [Formalism.BasicNotions.gram_family S w, hN, conjTranspose_submatrix_mul_mul_submatrix]
private theorem posIndex_Jpq_and_negIndex_Jpq (p q : ℕ) :
    GlobalTheory.Inertia.posIndex (Formalism.UG.Jpq p q) = p ∧ GlobalTheory.Inertia.negIndex (Formalism.UG.Jpq p q) = q := by
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ).IsHermitian := Matrix.isHermitian_one
  have h2 : (-1 : Matrix (Fin q) (Fin q) ℂ).IsHermitian := Matrix.isHermitian_one.neg
  have hp1 : GlobalTheory.Inertia.posIndex (1 : Matrix (Fin p) (Fin p) ℂ) = p := by
    rw [← Matrix.diagonal_one, GlobalTheory.Inertia.posIndex_diagonal]; simp
  have hn1 : GlobalTheory.Inertia.negIndex (1 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
    rw [← Matrix.diagonal_one, GlobalTheory.Inertia.negIndex_diagonal]; simp
  have hp1' : GlobalTheory.Inertia.posIndex (1 : Matrix (Fin q) (Fin q) ℂ) = q := by
    rw [← Matrix.diagonal_one, GlobalTheory.Inertia.posIndex_diagonal]; simp
  have hn1' : GlobalTheory.Inertia.negIndex (1 : Matrix (Fin p) (Fin p) ℂ) = 0 := by
    rw [← Matrix.diagonal_one, GlobalTheory.Inertia.negIndex_diagonal]; simp
  unfold Formalism.UG.Jpq
  rw [GlobalTheory.Inertia.posIndex_fromBlocks h1 h2, GlobalTheory.Inertia.negIndex_fromBlocks h1 h2,
    GlobalTheory.Inertia.posIndex_neg, GlobalTheory.Inertia.negIndex_neg, hp1, hn1', hn1, hp1']
  simp
private theorem posIndex_negIndex_of_hasSignature {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} {p q : ℕ}
    (h : Formalism.UG.HasSignature J p q) :
    GlobalTheory.Inertia.posIndex J = p ∧ GlobalTheory.Inertia.negIndex J = q := by
  obtain ⟨e, P, hP⟩ := h
  rw [cT_sig_eq_conjTranspose] at hP
  have hR : ((P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).map (starRingEnd ℂ)).det ≠ 0 := by
    have h1 : ((P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).det := by
      rw [RingHom.map_det]; rfl
    rw [h1, map_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have hA : ((P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).map (starRingEnd ℂ))ᵀ =
      (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hC : ((P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).map (starRingEnd ℂ)).map (starRingEnd ℂ) =
      (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
    ext i j; simp
  have hK := GlobalTheory.Inertia.posIndex_congr (J.reindex e e) hR
  have hK' := GlobalTheory.Inertia.negIndex_congr (J.reindex e e) hR
  rw [hA, hC, hP] at hK hK'
  have hJ : J.reindex e e = J.submatrix e.symm e.symm := rfl
  rw [hJ, GlobalTheory.Inertia.posIndex_submatrix_equiv] at hK
  rw [hJ, GlobalTheory.Inertia.negIndex_submatrix_equiv] at hK'
  exact ⟨hK.symm.trans (posIndex_Jpq_and_negIndex_Jpq p q).1, hK'.symm.trans (posIndex_Jpq_and_negIndex_Jpq p q).2⟩
private theorem hasSignature_of_posIndex_of_negIndex {c p q : ℕ} {G : Matrix (Fin c) (Fin c) ℂ} (hG : G.IsHermitian)
    (hG0 : G.det ≠ 0) (hp : GlobalTheory.Inertia.posIndex G = p) (hq : GlobalTheory.Inertia.negIndex G = q) :
    Formalism.UG.HasSignature G p q := by
  have hpq : p + q = c := by
    have := GlobalTheory.Inertia.posIndex_add_negIndex hG hG0
    simpa [hp, hq] using this
  obtain ⟨e⟩ : Nonempty (Fin c ≃ Fin p ⊕ Fin q) := ⟨(finCongr hpq.symm).trans finSumFinEquiv.symm⟩
  have hJh : (Formalism.UG.Jpq p q).IsHermitian := by
    unfold Formalism.UG.Jpq
    exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp) Matrix.isHermitian_one.neg
  have hH : ((Formalism.UG.Jpq p q).submatrix e e).IsHermitian := hJh.submatrix e
  have hH0 : ((Formalism.UG.Jpq p q).submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]; exact Jpq_det_ne_zero p q
  have hHp : GlobalTheory.Inertia.posIndex G = GlobalTheory.Inertia.posIndex ((Formalism.UG.Jpq p q).submatrix e e) := by
    rw [GlobalTheory.Inertia.posIndex_submatrix_equiv, (posIndex_Jpq_and_negIndex_Jpq p q).1, hp]
  obtain ⟨P, hP0, hP⟩ := (GlobalTheory.Inertia.exists_congr_iff_posIndex_eq hG hG0 hH hH0).mpr hHp
  apply hasSignature_of_frame (by simp [hpq]) ((P.map (starRingEnd ℂ)).submatrix id e.symm)
  rw [conjTranspose_submatrix_mul_mul_submatrix]
  have hA : (P.map (starRingEnd ℂ))ᴴ = Pᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hA, hP]
  simp
private theorem isHermitian_map_gram_of_star_compatible (S : Formalism.BasicNotions.HSpace E) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) {ι : Type} (v : ι → S.V) :
    ((Matrix.of fun i j => S.hT (v i) (v j)).map τ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.of_apply]
  rw [← starRingEnd_apply, ← hτ]
  congr 1
  have h := S.herm.eq (v j) (v i)
  rwa [starRingEnd_apply] at h
end
end GlobalTheory.FrameComplement
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameComplement
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.FrameComplement
theorem _root_.solution (hτ : ∀ (τ : E →+* ℂ) a, τ (star a) = starRingEnd ℂ (τ a))
    (X Y : Formalism.BasicNotions.HSpace E) (ι : X.V →ₗ[E] Y.V) (hι : X.IsIsomEmb Y ι) {c p q : ℕ}
    (hc : Y.rank = X.rank + c) (hX : ∀ τ : E →+* ℂ, Formalism.UG.HasSignature (X.gram.map τ) X.rank 0)
    (hY : ∀ τ : E →+* ℂ, Formalism.UG.HasSignature (Y.gram.map τ) (X.rank + p) q) :
    ∃ b : Fin c → Y.V, (∀ i x, Y.hT (ι x) (b i) = 0) ∧ (Matrix.of fun i l => Y.hT (b i) (b l)).det ≠ 0 ∧
      (∀ τ : E →+* ℂ, Formalism.UG.HasSignature ((Matrix.of fun i l => Y.hT (b i) (b l)).map τ) p q) ∧
      ∃ a : E, a ≠ 0 ∧ Y.gram.det = star a * a * X.gram.det * (Matrix.of fun i l => Y.hT (b i) (b l)).det := by
  classical
  obtain ⟨b, hbo, hbli⟩ := exists_basis X Y ι hι hc
  have hbo' : ∀ i x, Y.hT (b i) (ι x) = 0 := by
    intro i x
    rw [← Y.herm.eq (ι x) (b i), hbo i x, map_zero]
  have hι' : ∀ x y, Y.hT (ι x) (ι y) = X.hT x y := hι
  have hcard : Fintype.card (Fin X.rank ⊕ Fin c) = Module.finrank E Y.V := by
    rw [Y.rank_eq, hc]; simp
  obtain ⟨w, hw⟩ : ∃ w : Module.Basis (Fin X.rank ⊕ Fin c) E Y.V,
      ⇑w = Sum.elim (fun a => ι (X.frame a)) b :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' _ hbli hcard⟩
  have hGw : (Matrix.of fun i l => Y.hT (w i) (w l)) =
      Matrix.fromBlocks X.gram 0 0 (Matrix.of fun i l => Y.hT (b i) (b l)) := by
    ext (i|i) (l|l) <;> simp [hw, hι', hbo, hbo', Formalism.BasicNotions.HSpace.gram]
  have hdetY : Y.gram.det ≠ 0 := gram_det_ne Y
  obtain ⟨a, ha, hYa⟩ := det_gram_basis Y w
  rw [hGw, Matrix.det_fromBlocks_zero₂₁] at hYa
  have hGb : (Matrix.of fun i l => Y.hT (b i) (b l)).det ≠ 0 := by
    intro h0; apply hdetY; rw [hYa, h0, mul_zero, mul_zero]
  refine ⟨b, hbo, hGb, ?_, a, ha, by rw [hYa]; ring⟩
  intro τ
  have hXs := posIndex_negIndex_of_hasSignature (hX τ)
  have hYs := posIndex_negIndex_of_hasSignature (hY τ)
  have hcard' : Fintype.card (Fin Y.rank) = Fintype.card (Fin X.rank ⊕ Fin c) := by simp [hc]
  obtain ⟨eY⟩ : Nonempty (Fin Y.rank ≃ Fin X.rank ⊕ Fin c) := ⟨Fintype.equivOfCardEq hcard'⟩
  obtain ⟨P, hP0, hP⟩ := exists_det_ne_zero_gram_basis_eq_conj_gram Y w eY
  have hA : (Pᴴ).map τ = ((P.map τ).map (starRingEnd ℂ))ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, hτ]
  have hC : P.map τ = ((P.map τ).map (starRingEnd ℂ)).map (starRingEnd ℂ) := by
    ext i j; simp
  have hR : ((P.map τ).map (starRingEnd ℂ)).det ≠ 0 := by
    have h1 : ((P.map τ).map (starRingEnd ℂ)).det = starRingEnd ℂ (τ P.det) := by
      rw [RingHom.map_det, RingHom.map_det]; rfl
    rw [h1, map_ne_zero, map_ne_zero]
    exact hP0
  have hK : ((Matrix.of fun i l => Y.hT (w i) (w l)).map τ).submatrix eY eY =
      ((P.map τ).map (starRingEnd ℂ))ᵀ * Y.gram.map τ *
        ((P.map τ).map (starRingEnd ℂ)).map (starRingEnd ℂ) := by
    rw [Matrix.submatrix_map, hP, Matrix.map_mul, Matrix.map_mul, hA, ← hC]
  have hpos := GlobalTheory.Inertia.posIndex_submatrix_equiv ((Matrix.of fun i l => Y.hT (w i) (w l)).map τ) eY
  have hneg := GlobalTheory.Inertia.negIndex_submatrix_equiv ((Matrix.of fun i l => Y.hT (w i) (w l)).map τ) eY
  rw [hK, GlobalTheory.Inertia.posIndex_congr _ hR] at hpos
  rw [hK, GlobalTheory.Inertia.negIndex_congr _ hR] at hneg
  have hXh : (X.gram.map τ).IsHermitian := isHermitian_map_gram_of_star_compatible X τ (hτ τ) X.frame
  have hbh := isHermitian_map_gram_of_star_compatible Y τ (hτ τ) b
  rw [hGw, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero τ), Matrix.map_zero _ (map_zero τ),
    GlobalTheory.Inertia.posIndex_fromBlocks hXh hbh] at hpos
  rw [hGw, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero τ), Matrix.map_zero _ (map_zero τ),
    GlobalTheory.Inertia.negIndex_fromBlocks hXh hbh] at hneg
  have hb0 : ((Matrix.of fun i l => Y.hT (b i) (b l)).map τ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero]
    exact hGb
  refine hasSignature_of_posIndex_of_negIndex hbh hb0 ?_ ?_
  · omega
  · omega
end GlobalTheory.FrameComplement
