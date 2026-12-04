-- Prove2me | solution 1 for PositivityTheory.ThKF0.Chr.TA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:41.236462+00:00
-- url     : https://prove2.me/submissions/2c15cb04-006c-4cf9-a023-ed07fcfdab96

import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Theorems.hex_da.hex_a2.Thm_PositivityTheory_ThKF0_Chr_Ax_exists_char
import Theorems.hex_a6.hex_ad.Thm_PositivityTheory_ThKF0_Chr_det_conj_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1c.hex_4a.Thm_GlobalTheory_T_exists_unitaryDoubled_blockDiag_one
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
import Theorems.hex_02.hex_f9.Thm_PositivityTheory_ThKF0_Chr_Ax_box_E
import Theorems.hex_33.hex_3e.Thm_PositivityTheory_ThKF0_Chr_Ax_box_ne
import Theorems.hex_02.hex_9f.Thm_PositivityTheory_ThKF0_Chr_Ax_exists_E
import Theorems.hex_39.hex_15.Thm_PositivityTheory_ThKF0_Chr_Ax_exists_avg
import Theorems.hex_dd.hex_15.Thm_PositivityTheory_ThKF0_Chr_Ax_exists_diag
import Theorems.hex_ea.hex_04.Thm_PositivityTheory_ThKF0_Chr_IsSp_trans
import Theorems.hex_1f.hex_7e.Thm_PositivityTheory_ThKF0_Chr_box_cancel
import Theorems.hex_e5.hex_6f.Thm_PositivityTheory_ThKF0_Chr_box_ne
import Theorems.hex_1d.hex_2a.Thm_PositivityTheory_ThKF0_Chr_rel_dv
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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



set_option autoImplicit false
noncomputable section
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α α₁ β κ κ₁ : Type} [Fintype α] [DecidableEq α] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
  [Fintype κ] [Fintype κ₁] {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E}
  {JA : Matrix α α E} {JA₁ : Matrix α₁ α₁ E} {J : Matrix β β E} {ι : Matrix α α₁ E} {x y : α → E}
  {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}
namespace PositivityTheory.ThKF0.Chr
theorem _root_.solution [TopologicalSpace R] [TopologicalSpace E] [IsModuleTopology R E] [Module.Free R E] [Module.Finite R E]
    (h : Ax C ψ) (hI : AxInt C) (hS : IsSp S) (hj : Function.Injective j) (he : IsE C ψ S j e)
    (hcard : Fintype.card α = Fintype.card α₁ + 2)
    {d : Darboux (symp c ξ JA J) κ} {d₁ : Darboux (symp c ξ JA₁ J) κ₁}
    (hrel : ∀ u z, Rel S j (d.e u) (d₁.e z) ↔ ∃ b : β → E, u = ι * z + vecMulVec x b)
    {ρ : Type} [Fintype ρ] {i : ρ → κ} (hi : Function.Injective i) (hij : ∀ k, (∃ a, i a = k) ↔ ¬ ∃ a, j a = k)
    (θ : (β → E) ≃ₗ[R] (ρ → R)) (hθ : ∀ b, S (d.e (vecMulVec y b)) = (Function.extend i (θ b) 0, 0)) {χ : Eˣ →* Circle}
    {om : UG c J →* Module.End ℂ ((κ → R) → ℂ)} {om₁ : UG c J →* Module.End ℂ ((κ₁ → R) → ℂ)}
    (hW : IsUWeilB c C ψ ξ JA J d χ om) (hW₁ : IsUWeilB c C ψ ξ JA₁ J d₁ χ om₁)
    (hch : ∀ a : UG c (dbl J) →* ℂˣ, Continuous a → (∀ (p : UG c (dbl J)) (t : GL β E),
      p.1.1 * diagCols (E := E) β = diagCols (E := E) β * t.1 → a p = 1) → a = 1)
    (g : UG c J) : ∀ φ ∈ C.sp κ, e (om g φ) = om₁ g (e φ) := by
  obtain ⟨hs₀, dd, omd, hd, ⟨-, hs, hr⟩, hb⟩ := hW
  obtain ⟨hs₁₀, dd₁, omd₁, hd₁, ⟨-, hs₁, hr₁⟩, hb₁⟩ := hW₁
  have hj2 := hj.sumMap hj
  have hrel2 : ∀ u z, Rel (dbS S) (Sum.map j j) (dd.e u) (dd₁.e z) ↔ ∃ b : β ⊕ β → E, u = ι * z + vecMulVec x b := fun u z => by
    rw [← fromCols_toCols u, ← fromCols_toCols z, hd, hd₁]
    generalize u.toCols₁ = u₁, u.toCols₂ = u₂, z.toCols₁ = z₁, z.toCols₂ = z₂
    have e1 : ∀ b : β ⊕ β → E, ι * fromCols z₁ z₂ + vecMulVec x b =
        fromCols (ι * z₁ + vecMulVec x (b ∘ Sum.inl)) (ι * z₂ + vecMulVec x (b ∘ Sum.inr)) := fun b => by
      rw [mul_fromCols]
      ext i (k | k) <;> rfl
    refine (rel_dv hj).trans ⟨fun ⟨p, q⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · obtain ⟨b₁, rfl⟩ := (hrel _ _).1 p
      obtain ⟨b₂, rfl⟩ := (hrel _ _).1 q
      exact ⟨Sum.elim b₁ b₂, (e1 (Sum.elim b₁ b₂)).symm⟩
    · rw [e1, fromCols_ext_iff] at hb
      exact ⟨(hrel _ _).2 ⟨_, hb.1⟩, (hrel _ _).2 ⟨_, hb.2⟩⟩
  obtain ⟨E₂, hE⟩ := h.exists_E hS.dbS hj2
  obtain ⟨l, hl, hinv, hcyc⟩ := h.exists_diag κ₁
  have hdiag : ∀ z : Matrix α β E, dd.e (z * (diagCols (E := E) β)ᵀ) = dv (d.e z) (d.e z) := fun z => by
    rw [diagCols, transpose_fromRows, transpose_one, mul_fromCols, Matrix.mul_one, hd]
    rfl
  have hdiag₁ : ∀ z : Matrix α₁ β E, dd₁.e (z * (diagCols (E := E) β)ᵀ) = dv (d₁.e z) (d₁.e z) := fun z => by
    rw [diagCols, transpose_fromRows, transpose_one, mul_fromCols, Matrix.mul_one, hd₁]
    rfl
  obtain ⟨A, hAc, hA⟩ := h.exists_char hS.dbS hj2 hE hs.pres hs.adm hs₁.adm hs.cont hs₁.cont fun p w w₁ hw => by
    obtain ⟨u, rfl⟩ := dd.e.surjective w
    obtain ⟨z, rfl⟩ := dd₁.e.surjective w₁
    obtain ⟨b, rfl⟩ := (hrel2 u z).1 hw
    refine ⟨_, dd₁.e (actB c p z), (hrel2 (actB c p (ι * z + vecMulVec x b)) _).2 ⟨p.1.1 *ᵥ b, ?_⟩, hs.impl p _, fun φ hφ => ?_⟩
    · simp only [actB, Matrix.add_mul, Matrix.mul_assoc, vecMulVec_mul, vecMul_transpose]
    · refine (hs₁.impl p⁻¹ _ _ hφ).trans ?_
      rw [show actB c p⁻¹ (actB c p z) = z by simp [actB, Matrix.mul_assoc, ← transpose_mul]]
      rfl
  obtain ⟨L, hL, ⟨Ψ, hΨ, hne⟩, hLi, hLO⟩ := h.exists_avg hI hS hj hE hl hinv hcyc ρ i hi hij
  have hA1 : A = 1 := hch A hAc fun p t hp => by
    obtain ⟨g, hg, hdet⟩ := det_conj_mulVec θ t
    have e1 := hr L hL (fun z φ hφ => by rw [Darboux.rho, hdiag, hLi _ _ hφ]) p t hp Ψ hΨ
    have r1 := hr₁ l hl (fun z φ hφ => by rw [Darboux.rho, hdiag₁, hinv _ _ hφ]) p t hp
    set m : ℝ := (C.modu (Units.map (Algebra.norm R : E →* R) (GeneralLinearGroup.det t)) : ℝ) with hm
    have hm0 : 0 < m := by
      rw [hm]; exact_mod_cast pos_iff_ne_zero.2 ((Group.isUnit _).map C.modu).ne_zero
    have hf : ∀ n : ℕ, (χ (GeneralLinearGroup.det t) : ℂ) * ((m ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := fun n =>
      mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hm0 _).ne')
    have hy : ∀ b, S.symm (Function.extend i (θ b) 0, 0) = d.e (vecMulVec y b) := fun b => by
      rw [← hθ, S.symm_apply_apply]
    have e2 := hLO (omd p) (A p * ((χ (GeneralLinearGroup.det t) : ℂ) * ((m ^ ((Fintype.card α₁ : ℝ) / 2) : ℝ) : ℂ))) g
      (mul_ne_zero (A p).ne_zero (hf _)) (hs.pres p) (fun u φ hφ => by
        obtain ⟨b, rfl⟩ := θ.surjective u
        rw [hg, hy, hy, ← hdiag, ← hdiag]
        refine (hs.impl p _ φ hφ).trans ?_
        rw [actB, Matrix.mul_assoc, ← transpose_mul, hp,
          transpose_mul, ← Matrix.mul_assoc, vecMulVec_mul, vecMul_transpose]
        rfl) (fun φ hφ => by rw [hA p φ hφ, map_smul, r1 _ (hE.maps φ hφ), smul_eq_mul]; ring) Ψ hΨ
    have e3 := mul_right_cancel₀ hne (e1.symm.trans e2)
    have e4 : m ^ ((Fintype.card α : ℝ) / 2) = m ^ ((Fintype.card α₁ : ℝ) / 2) * m := by
      rw [← Real.rpow_add_one hm0.ne', hcard]
      congr 1
      push_cast
      ring
    rw [hdet, ← hm, mul_assoc, mul_assoc, ← Complex.ofReal_mul, ← e4] at e3
    exact Units.ext ((mul_eq_right₀ (hf _)).1 e3.symm)
  obtain ⟨gd, hgd⟩ := GlobalTheory.T.exists_unitaryDoubled_blockDiag_one R E c β J g
  obtain ⟨φ₁, h₁, φ₂, h₂, hne₂⟩ := h.box_ne hS hj hE hcyc
  obtain ⟨B, hB, hBe⟩ := h.box_E hS hj he hE φ₂ h₂
  have hB0 : B ≠ 0 := fun e0 => hne₂ (by
    rw [hBe _ h₁, e0, show boxFun (e φ₁) (0 : (κ₁ → R) → ℂ) = 0 from funext fun x => mul_zero _, map_zero])
  intro φ hφ
  have e6 := hA gd _ (h.box _ _ _ hφ _ h₂)
  rw [hA1, hb g gd hgd _ hφ _ h₂, hBe _ (hs₀.pres _ _ hφ), hBe _ hφ, hb₁ g gd hgd _ (he.maps _ hφ) _ hB] at e6
  exact box_cancel hB0 (e6.trans (one_smul _ _))
end PositivityTheory.ThKF0.Chr
