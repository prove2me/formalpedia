-- Prove2me | solution 1 for UpperTheory.TP.RP.frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:04.427746+00:00
-- url     : https://prove2.me/submissions/8640efad-4fef-494f-8aa8-957d66e5eac9

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_90.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_Frames
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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


section
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
namespace UpperTheory.TP.RP.HermitianFrame
private theorem incM_map' {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n m : Type}
    (J : Matrix n m E) {w : InfinitePlace F} (τ : EmbOver E w) : (incM F J).map (piInf τ) = J.map τ.1 := by
  ext i j
  simp [incM, piInf, compInf, inclR, infEmb_tmul]
private theorem jm_eq_one (n : ℕ) : Jm n 0 = 1 := by
  ext a b
  rcases a with a | a
  · rcases b with b | b
    · simp [Jm, Formalism.UG.Jpq, Matrix.one_apply]
    · exact b.elim0
  · exact a.elim0
private theorem mul_io {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) : (g * io m) a (Sum.inl b) = g a b := by
  simp [Matrix.mul_apply, io]
private theorem io_mul {m : ℕ} {κ : Type} (Z : Matrix (Ix m 0) κ ℂ) (a : Fin m) (b : κ) : (io m * Z) a b = Z (Sum.inl a) b := by
  simp [Matrix.mul_apply, io, Fintype.sum_sum_type]
private theorem io_map_star (m : ℕ) : (io m).map star = io m := by
  ext i j
  rcases j with j | j
  · by_cases h : i = j <;> simp [io, h]
  · exact j.elim0
private theorem io_mul_tr (m : ℕ) : io m * (io m)ᵀ = 1 := by
  ext a b
  rw [io_mul]
  by_cases h : a = b <;> simp [io, h, Matrix.one_apply, eq_comm]
private theorem tr_mul_io (m : ℕ) : (io m)ᵀ * io m = 1 := by
  ext a b
  rcases a with a | a
  · rcases b with b | b
    · by_cases h : a = b
      · subst h; simp [Matrix.mul_apply, io]
      · simp [Matrix.mul_apply, io, h, Ne.symm h]
    · exact b.elim0
  · exact a.elim0
private theorem frame_io {m : ℕ} (z c : ℂ) (hc : c ≠ 0) (h : z * (c * star c) = 1) :
    IsFrame (P := m) (Q := 0) (z • (1 : Matrix (Fin m) (Fin m) ℂ)) (c • io m) := by
  refine ⟨?_, c⁻¹ • (io m)ᵀ, ?_⟩
  · have : (c • io m).map star = star c • io m := by
      ext i j
      have e := congrFun (congrFun (io_map_star m) i) j
      simp only [Matrix.map_apply] at e
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', e]
    rw [this, jm_eq_one, Matrix.transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, tr_mul_io, smul_smul]
    have e : star c * (z * c) = 1 := by rw [← h]; ring
    rw [e, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, io_mul_tr, smul_smul, mul_inv_cancel₀ hc, one_smul]
private theorem cartan_pos {m : ℕ} (r : ℝ) (hr : 0 < r) (θ : Matrix (Fin m) (Fin m) ℂ)
    (h : IsCartan ((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) θ) : θ = 1 := by
  obtain ⟨h2, -, hp⟩ := h
  have key : ∀ u : Fin m → ℂ, θ *ᵥ u = u := by
    intro u
    by_contra hne
    set v : Fin m → ℂ := u - θ *ᵥ u with hv
    have hv0 : v ≠ 0 := fun e => hne (sub_eq_zero.mp e).symm
    have hθ : θ *ᵥ v = -v := by
      rw [hv, Matrix.mulVec_sub, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, neg_sub]
    have := hp v hv0
    rw [hθ] at this
    have e : ((-v) ⬝ᵥ ((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ star v).re = -(r * ∑ i, Complex.normSq (v i)) := by
      simp [dotProduct, Matrix.smul_mulVec, Complex.mul_conj, Finset.mul_sum, Complex.normSq_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at this
    have : 0 ≤ r * ∑ i, Complex.normSq (v i) := mul_nonneg hr.le (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    linarith
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
private theorem sig_pos {m : ℕ} (hm : 0 < m) (z : ℂ) (h : HasSig (z • (1 : Matrix (Fin m) (Fin m) ℂ)) m 0) :
    ∃ r : ℝ, 0 < r ∧ z = r := by
  obtain ⟨-, A, hA⟩ := h
  let a : Fin m := ⟨0, hm⟩
  have e := congrFun (congrFun hA (Sum.inl a)) (Sum.inl a)
  set s : ℝ := ∑ k, Complex.normSq (A k (Sum.inl a)) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have e2 : z * (s : ℂ) = 1 := by
    have : (Aᵀ * (z • (1 : Matrix (Fin m) (Fin m) ℂ)) * A.map star) (Sum.inl a) (Sum.inl a) = z * (s : ℂ) := by
      simp [Matrix.mul_apply, hs, Finset.mul_sum, Complex.mul_conj, Matrix.smul_mul, mul_assoc]
    rw [← this, e]
    simp
  have hsne : (s : ℂ) ≠ 0 := fun h0 => by rw [h0] at e2; simp at e2
  have hsr : s ≠ 0 := fun h0 => hsne (by simp [h0])
  refine ⟨s⁻¹, inv_pos.mpr (lt_of_le_of_ne hs0 hsr.symm), ?_⟩
  push_cast
  exact eq_inv_of_mul_eq_one_left e2
private theorem key (m : ℕ) (z : ℂ) (h : HasSig (z • (1 : Matrix (Fin m) (Fin m) ℂ)) m 0) :
    ∃ c : ℂ, c ≠ 0 ∧ IsFrame (P := m) (Q := 0) (z • (1 : Matrix (Fin m) (Fin m) ℂ)) (c • io m) ∧
      ∀ θ : Matrix (Fin m) (Fin m) ℂ, IsCartan (z • (1 : Matrix (Fin m) (Fin m) ℂ)) θ → θ = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_ne_zero, ⟨Subsingleton.elim _ _, 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨r, hr, rfl⟩ := sig_pos hm z h
    have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ), by exact_mod_cast (inv_pos.mpr hq).ne', frame_io _ _ (by exact_mod_cast (inv_pos.mpr hq).ne') ?_,
      fun θ hθ => cartan_pos r hr θ hθ⟩
    have e : r * ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) = 1 := by
      have := Real.mul_self_sqrt hr.le
      field_simp
      nlinarith
    have : (r : ℂ) * ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt r)⁻¹ : ℝ) : ℂ)) = ((r * ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) : ℝ) : ℂ) := by
      simp
    rw [this, e]
    simp
end UpperTheory.TP.RP.HermitianFrame
end

set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
open UpperTheory.TP.RP.HermitianFrame
namespace UpperTheory.TP.RP
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Base (maximalRealSubfield E) E) (n d : ℕ) (X : Spc (maximalRealSubfield E) E n)
      (W : Spc (maximalRealSubfield E) E d) (δ : E), X.IsHerm (UpperTheory.TP.cj E) B n 0 → W.IsSkew (UpperTheory.TP.cj E) B d 0 → X.J = 1 → W.J = δ • (1 : Matrix (Fin d) (Fin d) E) →
      ∃ (A : InfinitePlace (maximalRealSubfield E) → Matrix (Fin n) (Ix n 0) ℂ) (C : InfinitePlace (maximalRealSubfield E) → Matrix (Fin d) (Ix d 0) ℂ),
        Framed B.emb (incM (maximalRealSubfield E) X.J) (incM (maximalRealSubfield E) W.J) 1 Complex.I A C ∧ (∀ w, X.θ w * A w = A w * Jm n 0) ∧ (∀ w, W.θ w * C w = C w * Jm d 0) ∧
        (∀ w (g : Matrix (Fin n) (Fin n) ℂ) (Y : Mat n 0), g * A w = A w * NormedSpace.exp Y → ∀ a b, g a b = NormedSpace.exp Y (Sum.inl a) (Sum.inl b)) ∧
        ∀ w (g : Matrix (Fin d) (Fin d) ℂ) (Y : Mat d 0), g * C w = C w * NormedSpace.exp Y → ∀ a b, g a b = NormedSpace.exp Y (Sum.inl a) (Sum.inl b) := by
  intro E _ _ _ B n d X W δ hX hW hXJ hWJ
  have hM : ∀ w, X.J.map (B.emb w).1 = (1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun w => by
    rw [hXJ, one_smul]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hN : ∀ w, Complex.I • W.J.map (B.emb w).1 =
      (Complex.I * (B.emb w).1 δ) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun w => by
    rw [hWJ]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hθX : ∀ w, X.θ w = 1 := fun w => by
    have := hX.cartan w
    rw [hM w] at this
    exact cartan_pos 1 one_pos _ (by simpa using this)
  have hsig : ∀ w, HasSig ((Complex.I * (B.emb w).1 δ) • (1 : Matrix (Fin d) (Fin d) ℂ)) d 0 := fun w => by
    rw [← hN w]; exact hW.sig w
  choose c hc0 hcF hcθ using fun w => key d _ (hsig w)
  have hθW : ∀ w, W.θ w = 1 := fun w => hcθ w _ (by rw [← hN w]; exact hW.cartan w)
  refine ⟨fun _ => io n, fun w => c w • io d, ⟨one_mul _, fun w => ?_, fun w => ?_⟩, fun w => ?_, fun w => ?_, fun w g Y h a b => ?_, fun w g Y h a b => ?_⟩
  · rw [incM_map', one_smul, hM w]
    have := frame_io (m := n) 1 1 one_ne_zero (by simp)
    simpa using this
  · rw [incM_map', hN w]
    exact hcF w
  · simp only [hθX w, jm_eq_one, Matrix.one_mul, Matrix.mul_one]
  · simp only [hθW w, jm_eq_one, Matrix.one_mul, Matrix.mul_one]
  · have := congrFun (congrFun h a) (Sum.inl b)
    rwa [mul_io, io_mul] at this
  · have e := congrFun (congrFun h a) (Sum.inl b)
    rw [Matrix.mul_smul, Matrix.smul_mul] at e
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    rw [mul_io, io_mul] at e
    exact mul_left_cancel₀ (hc0 w) e
end UpperTheory.TP.RP
