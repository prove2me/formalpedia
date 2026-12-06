-- Prove2me | solution 2 for Formalism.L2.KerInert.ThetaInverseLemmas.keyInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:51.651354+00:00
-- url     : https://prove2.me/submissions/80929240-e869-4b18-b40a-4b24630d039e

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_range
import Theorems.hex_a0.hex_38.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_zp
import Theorems.hex_b2.hex_0f.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_pow_dvd_of_norm
import Theorems.hex_c5.hex_6a.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_isAlg
import Theorems.hex_62.hex_ce.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauK_nat
import Theorems.hex_3e.hex_2a.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauKc_nat
import Theorems.hex_c4.hex_a7.Thm_P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_38.hex_72.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp_eq_one
import Theorems.hex_3a.hex_55.Thm_Formalism_MainNotions_Ext_CutA_norm_int_zp_eq_one
import Theorems.hex_48.hex_68.Thm_Formalism_MainNotions_Ext_CutA_tauK_mul
import Theorems.hex_36.hex_f1.Thm_Formalism_MainNotions_Ext_CutA_tauKc_mul
import Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_tau_norm
import Theorems.hex_e6.hex_a4.Thm_Formalism_MainNotions_Ext_CutA_tau_trace
import Theorems.hex_41.hex_14.Thm_Formalism_MainNotions_Ext_CutA_zc_int
import Theorems.hex_2e.hex_45.Thm_Formalism_MainNotions_Ext_okp_mul
import Theorems.hex_c1.hex_a3.Thm_Formalism_MainNotions_Ext_tauKp_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_dc.hex_ed.Thm_PI_ExpIntWProof_Key_Fx_neg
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ThetaInverseLemmas
theorem _root_.solution (k : D.host.K) (h1 : ‖tauK D lam k‖ ≤ 1) (h2 : ‖tauKc D lam k‖ ≤ 1) :
    (tauK D lam k, tauKc D lam k) ∈ OKp D lam := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy0, hyI⟩ := (isAlg D k).exists_integral_multiple
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y = m ∨ y = -m := ⟨y.natAbs, Int.natAbs_eq y⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rcases hm with h | h <;> simp [h] at hy0
  have hy : IsIntegral ℤ ((y : D.host.K) * k) := by rwa [zsmul_eq_mul] at hyI
  have hmI : IsIntegral ℤ ((m : D.host.K) * k) := by
    rcases hm with h | h
    · subst h
      simpa using hy
    · subst h
      have e : ((m : D.host.K)) * k = -((((-(m : ℤ)) : ℤ) : D.host.K) * k) := by push_cast; ring
      rw [e]
      exact hy.neg
  obtain ⟨e, n', hn', hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  let c : 𝓞 D.host.K := ⟨(m : D.host.K) * k, hmI⟩
  have hcK : ((c : 𝓞 D.host.K) : D.host.K) = (m : D.host.K) * k := rfl
  have ht := tau_trace D lam c
  have hn := tau_norm D lam c
  rw [hcK, tauK_mul, tauKc_mul, tauK_nat, tauKc_nat] at ht hn
  generalize (Algebra.norm ℤ (1 + c) - Algebra.norm ℤ c - 1 : ℤ) = T at ht
  generalize (Algebra.norm ℤ c : ℤ) = Nn at hn
  have hn'1 : ‖(n' : ℂ_[p])‖ = 1 := by
    have := norm_int_cp_eq_one (p := p) (n' : ℤ) (by exact_mod_cast hn')
    simpa using this
  have hmc : (m : ℂ_[p]) = (p : ℂ_[p]) ^ e * n' := by rw [hmn]; push_cast; ring
  have hnorm_m : ‖(m : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ e := by
    rw [hmc, norm_mul, norm_pow, hn'1, mul_one]
  have hA : ‖(m : ℂ_[p]) * tauK D lam k‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [norm_mul, hnorm_m]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1
  have hB : ‖(m : ℂ_[p]) * tauKc D lam k‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [norm_mul, hnorm_m]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h2
  have hT : ‖(T : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [← ht]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)
  have hN : ‖(Nn : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ (2 * e) := by
    rw [← hn, norm_mul, two_mul, pow_add]
    exact mul_le_mul hA hB (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨t', rfl⟩ := pow_dvd_of_norm T e hT
  obtain ⟨n'', rfl⟩ := pow_dvd_of_norm Nn (2 * e) hN
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpe : (p : ℂ_[p]) ^ e ≠ 0 := pow_ne_zero _ hp0
  have hpe2 : (p : ℂ_[p]) ^ (2 * e) ≠ 0 := pow_ne_zero _ hp0
  have hsum : (n' : ℂ_[p]) * tauK D lam k + n' * tauKc D lam k = t' := by
    apply mul_left_cancel₀ hpe
    rw [hmc] at ht
    push_cast at ht
    linear_combination ht
  have hprod : ((n' : ℂ_[p]) * tauK D lam k) * (n' * tauKc D lam k) = n'' := by
    apply mul_left_cancel₀ hpe2
    rw [hmc] at hn
    push_cast at hn
    linear_combination hn
  let c' : D.host.K := (n' : D.host.K) * k
  have htc' : tauKp D lam c' = (n' : ℂ_[p]) * tauK D lam k := by
    rw [tauKp_apply]
    show tauK D lam ((n' : D.host.K) * k) = _
    rw [tauK_mul, tauK_nat]
  have hK : c' ^ 2 - (t' : D.host.K) * c' + (n'' : D.host.K) = 0 := by
    apply (tauKp D lam).injective
    rw [map_zero, map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, htc']
    linear_combination (↑n' * tauK D lam k) * hsum - hprod
  have hc'I : IsIntegral ℤ c' := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t' * Polynomial.X + Polynomial.C n'', ?_, ?_⟩
    · monicity!
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [eq_intCast]
      exact hK
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], zc u * (n' : ℂ_[p]) = 1 := by
    have h1 : ‖(n' : ℤ_[p])‖ = 1 := by
      simpa using norm_int_zp_eq_one (p := p) (n' : ℤ) (by exact_mod_cast hn')
    obtain ⟨w, hw⟩ := PadicInt.isUnit_iff.2 h1
    refine ⟨((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    have h4 : zc ((n' : ℤ_[p])) = (n' : ℂ_[p]) := by simpa using zc_int (p := p) (n' : ℤ)
    rw [← h4, ← zc_mul', ← hw, Units.inv_mul]
    simp [zc]
  let c'' : 𝓞 D.host.K := ⟨c', hc'I⟩
  have e1 : tauK D lam (c'' : D.host.K) = (n' : ℂ_[p]) * tauK D lam k := by
    show tauK D lam ((n' : D.host.K) * k) = _
    rw [tauK_mul, tauK_nat]
  have e2 : tauKc D lam (c'' : D.host.K) = (n' : ℂ_[p]) * tauKc D lam k := by
    show tauKc D lam ((n' : D.host.K) * k) = _
    rw [tauKc_mul, tauKc_nat]
  have hm' := okp_mul D lam _ _ (okp_zp D lam u) (okp_range D lam c'')
  rw [Prod.mk_mul_mk, e1, e2, ← mul_assoc, ← mul_assoc, hu, one_mul, one_mul] at hm'
  exact hm'
end Formalism.L2.KerInert.ThetaInverseLemmas
