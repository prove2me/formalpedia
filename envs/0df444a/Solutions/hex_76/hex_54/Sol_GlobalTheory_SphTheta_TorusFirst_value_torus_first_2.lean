-- Prove2me | solution 2 for GlobalTheory.SphTheta.TorusFirst.value_torus_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:57.359272+00:00
-- url     : https://prove2.me/submissions/35e425fb-6cac-4703-b09f-c146f86f4f43

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_48.hex_83.Thm_GlobalTheory_SphTheta_TorusFirst_tMat_single
import Theorems.hex_94.hex_5a.Thm_GlobalTheory_SphTheta_TorusFirst_dTor_mul_dInv
import Theorems.hex_31.hex_40.Thm_GlobalTheory_SphTheta_TorusFirst_selfDual_latT
import Theorems.hex_c2.hex_a1.Thm_GlobalTheory_SphTheta_TorusFirst_card_resF
import Theorems.hex_10.hex_24.Thm_GlobalTheory_SphTheta_TorusFirst_liftR_zero
import Theorems.hex_40.hex_f6.Thm_GlobalTheory_SphTheta_TorusFirst_sub_mem_iff
import Theorems.hex_cf.hex_57.Thm_GlobalTheory_SphTheta_TorusFirst_card_sum_vanish
import Theorems.hex_40.hex_11.Thm_GlobalTheory_SphTheta_TorusFirst_cayley_dInv
import Theorems.hex_46.hex_03.Thm_GlobalTheory_SphTheta_TorusFirst_fT_mem
import Theorems.hex_46.hex_1b.Thm_GlobalTheory_SphTheta_TorusFirst_fT_unique
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_26.hex_28.Thm_GlobalTheory_FinWeil_sumOp_transversal
import Theorems.hex_93.hex_ef.Thm_GlobalTheory_Hk3_LatModel_v_two
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_57.hex_f3.Thm_GlobalTheory_SphTheta_IsStd_fixes
import Theorems.hex_f7.hex_dc.Thm_GlobalTheory_SphTheta_IsStd_isHeis
import Theorems.hex_33.hex_bd.Thm_GlobalTheory_SphTheta_IsStd_selfDual
import Theorems.hex_9b.hex_79.Thm_GlobalTheory_T_exists_heisenbergInvariant_linearForm_isotropic_vacuum
import Theorems.hex_17.hex_79.Thm_GlobalTheory_T_heisenbergQuotientOpSum_vacuum_commensurable_selfDualLattice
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SphTheta.TorusFirst
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L) (ψ : AddChar L ℂ) (n n' : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] (ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M) (ω : GU σ n × GU σ n' →* Module.End ℂ M) (s : M), IsStd ϖ σ q δ ψ ρ ω s → CayleyRule q n' ρ (ω.comp (MonoidHom.inl _ _)) s → ∀ ℓ : M →ₗ[ℂ] ℂ, ℓ s = 1 → (∀ a ∈ mixLat L n' n, ∀ v, ℓ (ρ a v) = ℓ v) → (∀ x, (¬ ∃ a ∈ mixLat L n' n, x - a ∈ intMat L (Fin n') (Fin n)) → ℓ (ρ x s) = 0) → ∀ (k : Fin (n / 2)) (t : GU σ n), t.1.1 = tMat ϖ n (n / 2) (Pi.single k 1) → ℓ (ω (t, 1) s) = (-1) ^ n' * (q : ℂ) ^ (2 * ((n' / 2 : ℕ) : ℤ) - n') := by
  intro L _ _ ϖ σ q δ ψ n n' M _ _ ρ ω s hS hC ℓ hℓs hℓinv hℓ0 k t ht
  have hU := hS.1.unr
  have hϖ0 : ϖ ≠ 0 := fun h => by
    have := hU.2.2.2.1
    rw [h, map_zero] at this
    exact WithZero.zero_ne_coe this
  have hσϖ : σ ϖ = ϖ := hU.2.2.1
  have hH := hS.isHeis
  have hSD := hS.selfDual
  have hSD' : SelfDual (pairing σ δ ψ) (latT ϖ n n' k) := selfDual_latT hσϖ hϖ0 k hSD
  have htinv : (((t : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = diagonal (dInv ϖ n k) := by
    rw [Matrix.coe_units_inv, show ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = _ from ht, tMat_single]
    exact Matrix.inv_eq_right_inv (dTor_mul_dInv hϖ0 k)
  have hfixv : Fixes ρ (latT ϖ n n' k) (ω (t, 1) s) := by
    intro b hb
    have hn := hS.1.norm t 1 (b * diagonal (dTor ϖ n k))
    simp only [OneMemClass.coe_one, Units.val_one, Matrix.one_mul] at hn
    rw [htinv, Matrix.mul_assoc, dTor_mul_dInv hϖ0 k, Matrix.mul_one] at hn
    have := congrArg (fun f => f s) hn
    simp only [Module.End.mul_apply] at this
    refine this.symm.trans (congrArg _ (hS.fixes _ hb))
  obtain ⟨e, he1, he⟩ := GlobalTheory.T.exists_heisenbergInvariant_linearForm_isotropic_vacuum hH _ hSD s hS.2.1 hS.fixes hS.2.2.2 _ (fun a ha b hb => (hSD a).1 ha b hb)
  have hev : e (ω (t, 1) s) = ((-1) ^ n' * (q : ℂ) ^ n') ^ (-1 : ℤ) := by
    obtain ⟨hdet, hint, hord⟩ := cayley_dInv hU hS.v_two k
    have hg : (t⁻¹ : GU σ n).1.1 = diagonal (dInv ϖ n k) := htinv
    have := hC e he t⁻¹ (by rw [hg]; exact hdet) (by rw [hg]; exact hint)
    rw [hg, hord, he1, mul_one] at this
    simpa using this
  haveI : Finite (ResF L) := Nat.finite_of_card_ne_zero (by rw [card_resF hU]; have := hU.2.2.2.2.2.1; positivity)
  letI : Fintype (ResF L) := Fintype.ofFinite _
  obtain ⟨hsum, hidx⟩ := (sumOp_transversal hH _ _ hSD').1 s hS.fixes (Fin n' → ResF L) (fT ϖ n n' k)
    (fT_mem hϖ0 k) (fT_unique hU hϖ0 k)
  have hidx0 : idx (intMat L (Fin n') (Fin n)) (latT ϖ n n' k) ≠ 0 := by rw [hidx]; exact Fintype.card_ne_zero
  have hv := (GlobalTheory.T.heisenbergQuotientOpSum_vacuum_commensurable_selfDualLattice hH _ hSD s hS.2.1 hS.fixes hS.2.2.2 _ hSD' hidx0).2 e he1 he _ hfixv
  have hterm : ∀ y : Fin n' → ResF L, ℓ (ρ (fT ϖ n n' k y) s) =
      if ∀ r : Fin n', n' / 2 ≤ r.val → y r = 0 then 1 else 0 := by
    intro y
    split_ifs with hy
    · rw [hℓinv _ ?_ s, hℓs]
      intro r c
      have h0 : n' / 2 ≤ r.val → fT ϖ n n' k y r c = 0 := fun hr => by
        unfold fT
        split_ifs
        · rw [hy r hr, liftR_zero, mul_zero]
        · rfl
      refine ⟨fun hr => h0 (by omega), fun hr _ => by rw [h0 hr]; exact zero_mem _⟩
    · push_neg at hy
      obtain ⟨r, hr, hyr⟩ := hy
      refine hℓ0 _ ?_
      rintro ⟨a, ha, hxa⟩
      have h1 := hxa r (lo n k)
      have h2 : a r (lo n k) = 0 := (ha r (lo n k)).1 (Or.inr ⟨hr, by simp [lo]⟩)
      change fT ϖ n n' k y r (lo n k) - a r (lo n k) ∈ intL L at h1
      rw [h2, sub_zero] at h1
      unfold fT at h1
      rw [if_pos rfl] at h1
      have h3 := (sub_mem_iff hU hϖ0 (z := 0) (by rw [mul_zero]; exact zero_mem _) (y r)).1
        (by rw [zero_sub]; exact neg_mem h1)
      exact hyr (h3.trans ((Ideal.Quotient.eq_zero_iff_mem).2 ((Valuation.mem_maximalIdeal_iff _ _).2 (by simp))))
  rw [hv, map_smul, hsum, map_sum, hev, smul_eq_mul]
  simp_rw [hterm]
  have hc : (∑ y : Fin n' → ResF L, (if ∀ r : Fin n', n' / 2 ≤ r.val → y r = 0 then (1 : ℂ) else 0)) =
      ((Fintype.card (ResF L) : ℕ) : ℂ) ^ (n' / 2) := by
    convert card_sum_vanish (F := ResF L) n' (n' / 2) (Nat.div_le_self _ _)
  rw [Fintype.card_eq_nat_card, card_resF hU] at hc
  rw [hc]
  have hq : (q : ℂ) ≠ 0 := by have := hU.2.2.2.2.2.1; exact_mod_cast (by omega : q ≠ 0)
  have h1 : ((-1 : ℂ) ^ n')⁻¹ = (-1) ^ n' := by rw [← inv_pow, inv_neg, inv_one]
  rw [_root_.zpow_neg_one, zpow_sub₀ hq, show (2 * ((n' / 2 : ℕ) : ℤ)) = ((2 * (n' / 2) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast, mul_inv, h1, pow_mul]
  push_cast
  ring
end GlobalTheory.SphTheta.TorusFirst
