-- Prove2me | solution 1 for GlobalTheory.MomFin.moments_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:48:53.484394+00:00
-- url     : https://prove2.me/submissions/695669b5-d9c2-4f17-87dd-afad0f95ff3c

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_26.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegralStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnitStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_ec.hex_78.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedVectorTranslatesPrimeOrderIntegralStatement
import Definitions.hex_a2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLiftStatement
import Definitions.hex_84.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransportStatement
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_82.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePairStatement
import Definitions.hex_7c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedThetaVectorIsometryIsThetaStatement
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylorStatement
import Definitions.hex_8a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PairingScaledDirectionsEqPeriodPairingStatement
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbeddingStatement
import Definitions.hex_c9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftsLatticeMapMemSetupGoodLiftsStatement
import Definitions.hex_ca.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLatticeStatement
import Definitions.hex_4d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraicStatement
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOnPadicIntOfEqOnNaturalsMomentStatement
import Definitions.hex_ae.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitPeriodTranslatesMomentsFinite
import Theorems.hex_d8.hex_16.Thm_GlobalTheory_MomFin_U_zero
import Theorems.hex_0a.hex_de.Thm_GlobalTheory_MomFin_U_transport
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_MomFin_wop_transport
import Theorems.hex_54.hex_c6.Thm_GlobalTheory_MomFin_jet_transport
import Theorems.hex_f1.hex_24.Thm_GlobalTheory_MomFin_embV_sum
import Theorems.hex_27.hex_42.Thm_GlobalTheory_MomFin_kap_transport
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_7b.hex_31.Thm_Formalism_ELL_Lemma2Aux_norm_nat_eq_one
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_36.hex_eb.Thm_GlobalTheory_HeisOps_heisenberg
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_MomN_exists_per
import Theorems.hex_6c.hex_d4.Thm_GlobalTheory_MomOne_Basic_norm_nat_eq_one
import Theorems.hex_6e.hex_b0.Thm_GlobalTheory_MomOne_FormalMul_hs
import Theorems.hex_ab.hex_52.Thm_GlobalTheory_MomOne_Inh_norm_nat_eq_one
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_MomOne_ShiftComp_Hom_comp
import Theorems.hex_24.hex_94.Thm_GlobalTheory_MomOne_Translates_moments_of_translates
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_PadicComplexIso_exists_ringEquiv_extending
import Theorems.hex_93.hex_7a.Thm_GlobalTheory_T_algebraicDirection_scaled_embedding
import Theorems.hex_be.hex_c5.Thm_GlobalTheory_T_algebraicJets_of_algebraic_taylor
import Theorems.hex_be.hex_b5.Thm_GlobalTheory_T_cmBaseField_integers_and_curveIdeal_facts
import Theorems.hex_96.hex_c9.Thm_GlobalTheory_T_coefIn_weilOperator_translate_algebraic
import Theorems.hex_5b.hex_44.Thm_GlobalTheory_T_discOneScale_ratio_ideal_ring_algebraic_unit
import Theorems.hex_90.hex_77.Thm_GlobalTheory_T_eq_on_padicInt_of_eq_on_naturals_moment
import Theorems.hex_23.hex_40.Thm_GlobalTheory_T_exists_analyticSetup_periodLatticePair
import Theorems.hex_87.hex_c1.Thm_GlobalTheory_T_goodLift_eq_idempotent_lift
import Theorems.hex_07.hex_06.Thm_GlobalTheory_T_goodLiftsLattice_map_mem_setup_goodLifts
import Theorems.hex_90.hex_67.Thm_GlobalTheory_T_iteratedFDeriv_algebraic_directions_jet_transport
import Theorems.hex_79.hex_46.Thm_GlobalTheory_T_latticeJetsAreBoundedMoments_pullback
import Theorems.hex_29.hex_59.Thm_GlobalTheory_T_momentMeasure_norm_le_one_iff_latticeIntegral
import Theorems.hex_ea.hex_28.Thm_GlobalTheory_T_normalizedThetaVector_isometry_isTheta
import Theorems.hex_bc.hex_07.Thm_GlobalTheory_T_normalizedVector_translates_prime_order_integral
import Theorems.hex_1c.hex_e3.Thm_GlobalTheory_T_pairing_scaledDirections_eq_period_pairing
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_T_prime_pow_smul_goodLift_mem_setupLattice
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_0c.hex_ba.Thm_PI_KLW_NO_eps
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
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
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomFin
namespace GlobalTheory.MomFin
theorem _root_.solution : (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → B.EqP χ) → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → ∀ t : VC D N N', (∃ a : ℕ, 0 < a ∧ a • t ∈ La D B.tor L L') → ∀ α, taylor D (U D B.tor t (B.eNat χ N N' L L')) α ∈ Qbar) → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), p ≠ 2 → jacobiSym (-(D.host.d : ℤ)) p = 1 → Nat.Coprime (Ideal.absNorm cc) p → ∃ Ω : ℂ_[p], ‖Ω‖ = 1 ∧ GlobalTheory.MomT.MomentsAt D cc δ (B.eNat χ) lam Ω) := by
  intro hMv hAlg D cc δ B χ hcc hδ hχ p _ lam hp2 hjac hcop
  obtain ⟨hdp, hd16, -, -, -⟩ := GlobalTheory.T.cmBaseField_integers_and_curveIdeal_facts D
  have hSplit : GlobalTheory.MomOne.Split D.host.d p := Or.inr ⟨hp2, hjac⟩
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p lam
  obtain ⟨δ₀, θ, Ω, hPer⟩ := GlobalTheory.MomN.exists_per D.host.d p ι hdp hd16 hSplit
  obtain ⟨hTh, h12, hδ₀, hAll, hΩ, hLaws, hPerM⟩ := hPer
  obtain ⟨hQ, hUn⟩ := GlobalTheory.T.discOneScale_ratio_ideal_ring_algebraic_unit D cc δ δ₀ hcc hδ h12 p hp2 hcop
  have hne : δ / δ₀ ≠ 0 := by
    intro h; have := hUn ι; rw [h, map_zero, norm_zero] at this; exact zero_ne_one this
  have hδ0 : δ ≠ 0 := by intro h; apply hne; rw [h, zero_div]
  have hlam : lamC lam (δ / δ₀) = ι (δ / δ₀) := by rw [lamC, dif_pos hQ]; exact (hι ⟨_, hQ⟩).symm
  refine ⟨Ω * (Ideal.absNorm cc : ℂ_[p]) * lamC lam (δ / δ₀), ?_, ?_⟩
  · rw [norm_mul, norm_mul, hΩ, hlam, hUn ι, GlobalTheory.MomOne.Basic.norm_nat_eq_one (Nat.Coprime.symm hcop)]
    norm_num
  intro N N' L L' hA t ht
  obtain ⟨g, S, e, hSd, hSok, hLa, hhf, hbeta, hLaRep, hNN⟩ := GlobalTheory.T.exists_analyticSetup_periodLatticePair D cc δ B hcc hδ N N' L L' hA
  obtain ⟨N₀, hN₀, hN₀p, hN₀t⟩ := ht
  have hHm : S.Hm.IsHermitian := hSok.2.2.1.1
  have hd0 : 0 < S.d := hSd ▸ hdp.pos
  have hH := GlobalTheory.HeisOps.heisenberg g S.d S.Hm hd0 hHm
  refine ⟨N₀, hN₀p, fun r b hb => ?_⟩
  set F := B.eNat χ N N' L L' with hFdef
  set e' : (Fin g → ℂ) → ℂ := fun z => F (e.symm z) with he'
  have hTheta : S.IsTheta e' := GlobalTheory.T.normalizedThetaVector_isometry_isTheta D cc δ B χ hcc hδ hχ hδ0 N N' L L' hA g S e hSd hLa hhf
  have hF : ContDiff ℂ ⊤ F := by
    have : F = fun x => e' (e x) := by funext x; simp [e']
    rw [this]; exact hTheta.1.comp e.contDiff
  have hAlg0 : ∀ α, taylor D F α ∈ Qbar := by
    have := hAlg D cc δ B χ hcc hδ hχ N N' L L' hA 0 ⟨1, one_pos, by simp⟩
    simpa [U_zero] using this
  have hAJ : S.AlgJets δ₀ e' := GlobalTheory.T.algebraicJets_of_algebraic_taylor D cc δ δ₀ B N N' L L' F hQ hδ₀ hF hAlg0 g S e hLa hLaRep
  set bS : Fin r → Fin g → ℂ := fun i => e (δ • embV D B.tor (b i)) with hbSdef
  have hbS : S.NNBasis p bS := hNN p r b hcop hb
  have hN₀S : (N₀ : ℂ) • e t ∈ S.La := by
    rw [← map_smul, Nat.cast_smul_eq_nsmul, hLa]; exact hN₀t
  have ht' : S.PrimeTo p (e t) := ⟨N₀, hN₀, hN₀p, hN₀S⟩
  obtain ⟨Nμ, hμall⟩ := GlobalTheory.MomOne.Translates.moments_of_translates D.host.d p lam δ₀ θ ι Ω hdp hd16 hSplit hTh hδ₀
    hAll hι hΩ hLaws g S hSd hSok r bS hbS e' hTheta hAJ
  obtain ⟨μ, -, hM1⟩ := hμall (e t) ht'
  have hUt : JMB.opU S.Hm (e t) e' = fun z => U D B.tor t F (e.symm z) := U_transport D B.tor S.Hm e hhf t F
  have hUF : ContDiff ℂ ⊤ (U D B.tor t F) := by
    have : U D B.tor t F = fun x => JMB.opU S.Hm (e t) e' (e x) := by funext x; rw [hUt]; simp
    rw [this]; exact ((hH.2.2.1 (e t) e' hTheta.1).1).comp e.contDiff
  have hnorm : ‖μ‖ ≤ 1 := by
    have hG : ContDiff ℂ ⊤ (JMB.opU S.Hm (e t) e') := (hH.2.2.1 (e t) e' hTheta.1).1
    refine (GlobalTheory.T.momentMeasure_norm_le_one_iff_latticeIntegral p ι lam δ₀ Ω g S r bS (e t) _ μ hι hδ₀ hΩ hSok (hSd ▸ hSplit) hbS ht' hG hM1).2 ?_
    rw [hUt]
    have hE := GlobalTheory.T.normalizedVector_translates_prime_order_integral hMv D cc δ B hcc hδ p hp2 hjac hcop ι δ₀ θ Ω ⟨hTh, h12, hδ₀, hAll, hΩ, hLaws, hPerM⟩ χ hχ
      N N' L L' hA t ⟨N₀, hN₀, hN₀p, hN₀t⟩
    exact GlobalTheory.T.latticeJetsAreBoundedMoments_pullback p ι (VC D N N') (Fin g → ℂ) _ (La D B.tor L L') S.La.toAddSubgroup
      (e.symm : (Fin g → ℂ) →L[ℂ] VC D N N') (U D B.tor t F) hUF
      (fun x hx => ⟨1, Nat.coprime_one_left _, by
        rw [one_smul, ← hLa]; simpa using hx⟩) hE
  refine ⟨μ, hnorm, fun n y hy => ?_⟩
  have hyS := GlobalTheory.T.goodLiftsLattice_map_mem_setup_goodLifts D cc δ N N' L L' g S e p lam N₀ n hSd hLa y hy
  obtain ⟨hqy, m, eps, yt, hId, hm, hIm, hW, hK⟩ :=
    GlobalTheory.T.goodLift_eq_idempotent_lift p lam g S r bS e' (e t) hSok (hSd ▸ hSplit) hbS hTheta N₀ hN₀ hN₀p hN₀S n (e y) hyS
  set G := Wop D B.tor p y (U D B.tor t F) with hGdef
  have hWt : JMB.opW S.d S.Hm (e y) (JMB.opU S.Hm (e t) e') = fun z => G (e.symm z) :=
    wop_transport D B.tor S e hhf hSd p y t F hqy
  have hGc : ContDiff ℂ ⊤ G := by
    have : G = fun x => JMB.opW S.d S.Hm (e y) (JMB.opU S.Hm (e t) e') (e x) := by funext x; rw [hWt]; simp
    rw [this]; exact ((hH.2.2.1 (e y) _ (hH.2.2.1 (e t) e' hTheta.1).1).2).comp e.contDiff
  have hImLa : ∀ x ∈ La D B.tor L L', ∀ x' ∈ La D B.tor L L', ∃ k : ℤ, (Hf D B.tor x x').im = k := by
    intro x hx x' hx'
    obtain ⟨u, v, huv⟩ := hSok.2.2.2.2.2.2.1 (e x) ((hLa x).2 hx) (e x') ((hLa x').2 hx')
    exact ⟨v, by rw [← hhf]; exact hH.2.2.2.2.1 _ _ u v huv⟩
  have hyT : ∃ a : ℕ, 0 < a ∧ a • y ∈ La D B.tor L L' := by
    refine ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, ?_⟩
    rw [← hLa, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    exact GlobalTheory.T.prime_pow_smul_goodLift_mem_setupLattice g S p lam N₀ n hSok (e y) hyS
  have hqH : ∃ m : ℤ, qH D B.tor y = m := by
    obtain ⟨z, hz⟩ := hqy
    refine ⟨z, ?_⟩
    rw [qH, ← hz, JMB.beta, hhf, hSd, Complex.re_ofReal_mul]
  have hCoef : CoefIn D G Qbar := GlobalTheory.T.coefIn_weilOperator_translate_algebraic D B.tor N N' F (La D B.tor L L') p y t hF
    (fun s hs α => hAlg D cc δ B χ hcc hδ hχ N N' L L' hA s hs α) ⟨N₀, hN₀, hN₀t⟩ hyT hImLa hqH
  refine ⟨hCoef, fun k y' gf hg => ?_⟩
  set ys : Fin k → Fin g → ℂ := fun j => (δ₀ / δ) • e (δ • embV D B.tor (y' j)) with hysdef
  have hys : ∀ j, S.AlgDir (ys j) := fun j => GlobalTheory.T.algebraicDirection_scaled_embedding D cc δ δ₀ B N N' L L' hcc hA hQ hne g S e hLa (y' j)
  have hdir : ∀ j, δ₀⁻¹ • ys j = e (embV D B.tor (y' j)) := by
    intro j
    simp only [ys, map_smul, smul_smul]
    rw [show δ₀⁻¹ * (δ₀ / δ * δ) = 1 by field_simp, one_smul]
  have hf := GlobalTheory.T.eq_on_padicInt_of_eq_on_naturals_moment p lam Ω g S r n k bS (JMB.liftY p n eps bS yt) ys gf (fun a => by
    rw [hg a, ← hK a, kap_transport D B.tor S.Hm e hhf, embV_sum]
    have hs : e (δ • ∑ i, ((a i : ℕ) : ℂ) • embV D (tor0 D cc δ) (b i)) = ∑ i, ((a i : ℕ) : ℂ) • bS i := by
      simp only [bS, Finset.smul_sum, map_sum, map_smul, smul_comm δ]
    rw [hs]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (GlobalTheory.T.pairing_scaledDirections_eq_period_pairing D cc δ δ₀ B N N' g S e p lam Ω r b (y' j) _ hQ hne hcop hbeta).symm)
  obtain ⟨-, hμf⟩ := hM1 n m eps hId hm (fun _ i => hIm i) yt k ys hys gf hf
  rw [← hW, hWt] at hμf
  simp only [hdir] at hμf
  rw [jet_transport D e G hGc k] at hμf
  obtain ⟨-, hjet⟩ := GlobalTheory.T.iteratedFDeriv_algebraic_directions_jet_transport D cc δ p lam N N' G hGc hCoef k y'
  rw [hjet, ← hμf]
  rfl
end GlobalTheory.MomFin
