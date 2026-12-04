-- Prove2me | solution 1 for PositivityTheory.RgJS.cauchy_local_of_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:29:22.14749+00:00
-- url     : https://prove2.me/submissions/994658b1-94f4-4344-a032-5085109b5696

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_ca.hex_6d.Thm_PositivityTheory_RgJS_LocalizationEmbedding_cU_coe
import Theorems.hex_88.hex_11.Thm_PositivityTheory_RgJS_LocalizationEmbedding_jt_zero
import Theorems.hex_cd.hex_14.Thm_PositivityTheory_RgJS_LocalizationEmbedding_schur_conj
import Theorems.hex_71.hex_9a.Thm_PositivityTheory_RgJS_LocalizationEmbedding_padN_sum
import Theorems.hex_5b.hex_ef.Thm_PositivityTheory_RgJS_LocalizationEmbedding_padS_inj
import Theorems.hex_0c.hex_a0.Thm_PositivityTheory_RgJS_LocalizationEmbedding_emb_inj
import Theorems.hex_ec.hex_3e.Thm_PositivityTheory_RgJS_LocalizationEmbedding_loc_off
import Theorems.hex_ee.hex_a6.Thm_PositivityTheory_RgJS_LocalizationEmbedding_loc_emb
import Theorems.hex_a0.hex_2f.Thm_PositivityTheory_RgJS_LocalizationEmbedding_norm_X
import Theorems.hex_37.hex_43.Thm_PositivityTheory_RgJS_LocalizationEmbedding_qx
import Theorems.hex_57.hex_e9.Thm_PositivityTheory_RgJS_LocalizationEmbedding_qx_lt
import Theorems.hex_30.hex_c0.Thm_PositivityTheory_RgJS_LocalizationEmbedding_diag
import Theorems.hex_f7.hex_ca.Thm_PositivityTheory_RgJS_LocalizationEmbedding_diag_le
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open LocalizationEmbedding
namespace PositivityTheory.RgJS
theorem _root_.solution : Cauchy → SchurJT → JTPad → CauchyLoc := by
  intro hC hS _ m k q α β s hkm hq hα hβ hs
  have hβ' : ∀ j, ‖((cU (β j) : ℂˣ) : ℂ)‖ ≤ Real.sqrt q := fun j => by
    rw [cU_coe, Complex.norm_conj]
    exact hβ j
  have hcond : ‖(q : ℂ) ^ (-s)‖ * Real.sqrt q * Real.sqrt q < 1 := by
    rw [norm_X hq, qx hq s]
    exact qx_lt hq hs
  obtain ⟨hsumm, hsum⟩ := hC m k hkm α (fun j => cU (β j)) ((q : ℂ) ^ (-s)) _ _ hα hβ' hcond
  have hsumm' : Summable (fun l : {l : Fin k → ℕ // Antitone l} => ‖loc q α β s (emb l)‖) := by
    simpa only [loc_emb hS] using hsumm
  have hsum' : HasSum (fun l : {l : Fin k → ℕ // Antitone l} => loc q α β s (emb l))
      (∏ a : Fin m, ∏ b : Fin k, (1 - (α a : ℂ) * conj (β b : ℂ) * (q : ℂ) ^ (-s))⁻¹) := by
    simpa only [loc_emb hS, cU_coe] using hsum
  have hoff : ∀ l ∉ Set.range (emb (k := k)), loc q α β s l = 0 := fun l hl => loc_off α β s hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (0 : Fin k → ℤ) = emb (⟨0, antitone_const⟩ : {l : Fin k → ℕ // Antitone l}) := by
      funext i
      simp [emb]
    rw [h0, loc_emb hS, hS, hS]
    have hp : padN m (0 : Fin k → ℕ) = 0 := by
      funext i
      simp [padN]
    simp [hp, jt_zero]
  · exact (emb_inj.hasSum_iff hoff).mp hsum'
  · exact (emb_inj.summable_iff (f := fun l => ‖loc q α β s l‖) (fun l hl => by simp [hoff l hl])).mp hsumm'
  · have hsupp : Function.support (fun l => ‖loc q α β s l‖) ⊆ Set.range (emb (k := k)) := by
      intro l hl
      by_contra h
      exact hl (by simp [hoff l h])
    rw [← emb_inj.tsum_eq hsupp]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (q : ℝ) ^ (-s.re) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - (q : ℝ) ^ (1 - s.re))⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 ≤ (q : ℝ) ^ (1 - s.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlt := qx_lt hq hs
    have hc1 : 1 ≤ c := by
      rw [hc]
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hw := diag hC hS hq hs α hα
    have hv := diag hC hS hq hs β hβ
    have hwle := diag_le hq hs α hα
    have hvle := diag_le hq hs β hβ
    rw [← hx] at hw hwle hv hvle
    rw [← hc] at hwle hvle
    have hwS := hw.summable.comp_injective (padS_inj hkm)
    have hwle' := tsum_comp_le_tsum_of_inj hw.summable (fun L => by positivity) (padS_inj hkm)
    have hpt : ∀ l : {l : Fin k → ℕ // Antitone l}, ‖loc q α β s (emb l)‖ ≤
        (‖evalAt α (schur fun i => ((padS hkm l).1 i : ℤ))‖ ^ 2 * x ^ (∑ i, (padS hkm l).1 i) +
          ‖evalAt β (schur fun i => (l.1 i : ℤ))‖ ^ 2 * x ^ (∑ i, l.1 i)) / 2 := by
      intro l
      rw [loc_emb hS, schur_conj hS, norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_X hq, ← hx]
      simp only [padS, padN_sum hkm]
      have := mul_nonneg (sq_nonneg (‖evalAt α (schur fun i => (padN m l.1 i : ℤ))‖ -
        ‖evalAt β (schur fun j => (l.1 j : ℤ))‖)) (pow_nonneg hx0 (∑ j, l.1 j))
      nlinarith [this]
    have A := hw.tsum_eq
    have B := hv.tsum_eq
    rw [← A] at hwle
    rw [← B] at hvle
    have hkk : c ^ (k * k) ≤ c ^ (m * m) := pow_le_pow_right₀ hc1 (Nat.mul_le_mul hkm hkm)
    rw [← hc]
    calc ∑' l, ‖loc q α β s (emb l)‖
        ≤ ∑' l : {l : Fin k → ℕ // Antitone l},
            (‖evalAt α (schur fun i => ((padS hkm l).1 i : ℤ))‖ ^ 2 * x ^ (∑ i, (padS hkm l).1 i) +
              ‖evalAt β (schur fun i => (l.1 i : ℤ))‖ ^ 2 * x ^ (∑ i, l.1 i)) / 2 :=
          Summable.tsum_le_tsum hpt hsumm' ((hwS.add hv.summable).div_const 2)
      _ = ((∑' l, ‖evalAt α (schur fun i => ((padS hkm l).1 i : ℤ))‖ ^ 2 * x ^ (∑ i, (padS hkm l).1 i)) +
            ∑' l : {l : Fin k → ℕ // Antitone l}, ‖evalAt β (schur fun i => (l.1 i : ℤ))‖ ^ 2 * x ^ (∑ i, l.1 i)) / 2 := by
          rw [tsum_div_const]
          congr 1
          exact Summable.tsum_add hwS hv.summable
      _ ≤ c ^ (m * m) := by
          have h1 : (∑' l : {l : Fin k → ℕ // Antitone l},
              ‖evalAt α (schur fun i => ((padS hkm l).1 i : ℤ))‖ ^ 2 * x ^ (∑ i, (padS hkm l).1 i)) ≤
              ∑' L : {l : Fin m → ℕ // Antitone l}, ‖evalAt α (schur fun i => (L.1 i : ℤ))‖ ^ 2 * x ^ (∑ i, L.1 i) :=
            hwle'
          linarith [hwle, hvle, hkk, h1]
end PositivityTheory.RgJS
