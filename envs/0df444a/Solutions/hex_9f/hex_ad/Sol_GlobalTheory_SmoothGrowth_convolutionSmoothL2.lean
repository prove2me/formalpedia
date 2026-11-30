-- Prove2me | solution 1 for GlobalTheory.SmoothGrowth.convolutionSmoothL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:27.427132+00:00
-- url     : https://prove2.me/submissions/44f680c3-3868-4ab6-a8a0-e95209f7a1e3

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_c0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelicStatement
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzPropertiesStatement
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitaryStatement
import Definitions.hex_20.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalL2BoundHeightStatement
import Definitions.hex_14.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2
import Theorems.hex_8a.hex_c3.Thm_GlobalTheory_SmoothGrowth_integrableOn_of_sq
import Theorems.hex_52.hex_50.Thm_GlobalTheory_SmoothGrowth_integrable_mul_of_support
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_SmoothGrowth_continuous_of_smoothInf
import Theorems.hex_52.hex_4b.Thm_GlobalTheory_SmoothGrowth_continuous_of_open_invariant
import Theorems.hex_de.hex_b1.Thm_GlobalTheory_SmoothGrowth_locallyIntegrable_partial
import Theorems.hex_11.hex_dd.Thm_GlobalTheory_SmoothGrowth_conv_right_invariant
import Theorems.hex_7b.hex_3f.Thm_GlobalTheory_SmoothGrowth_conv_eq_partial
import Theorems.hex_c3.hex_88.Thm_GlobalTheory_SmoothGrowth_weak_integral_fixed
import Theorems.hex_a8.hex_d3.Thm_GlobalTheory_SmoothGrowth_inv_tau_le
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_c3.hex_9b.Thm_GlobalTheory_Dec_IsURep_exists_isOpOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_RightRegFund_rightReg_unitary_continuous
import Theorems.hex_d1.hex_f3.Thm_GlobalTheory_SmoothConv_continuous_of_smoothInf
import Theorems.hex_6f.hex_0d.Thm_GlobalTheory_T_local_L2_bound_height
import Theorems.hex_f5.hex_39.Thm_GlobalTheory_T_rightConvolution_operator_ae_eq_integral_adelic
import Theorems.hex_84.hex_05.Thm_GlobalTheory_T_smooth_continuous_convolution_realPointsUnitary
import Theorems.hex_4c.hex_14.Thm_GlobalTheory_T_truncatedLeastLatticeSize_lipschitz_properties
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothGrowth
namespace GlobalTheory.SmoothGrowth
theorem _root_.solution : ConvolutionSmoothL2 := by
  intro B g hn hg a ha hac
  obtain ⟨hT2, hL, hS, hKc, -, ⟨K₀, hK₀⟩, hlev⟩ := GlobalTheory.CongTop.adelic_topology B.I
  obtain ⟨hKo, ⟨K, hK⟩, -⟩ := hlev g hg
  obtain ⟨hR1, hmul, hnorm, hcont, hext⟩ := GlobalTheory.RightRegFund.rightReg_unitary_continuous B
  haveI : (muInf B.I).IsHaarMeasure := by unfold muInf; infer_instance
  haveI : SigmaFinite (muInf B.I) := by unfold muInf; infer_instance
  haveI : BorelSpace B.I.GA := inferInstance
  have hμ : B.I.muA B.μf = (muInf B.I).prod B.μf := rfl
  haveI : (B.I.muA B.μf).IsMulLeftInvariant := by rw [hμ]; infer_instance
  haveI : IsFiniteMeasureOnCompacts (B.I.muA B.μf) := by rw [hμ]; infer_instance
  have hsub : B.I.Kg g ⊆ B.I.Kset := fun _ h => h.1
  have hKcl : IsClosed (B.I.Kg g) := by
    rw [← hK] at hKo ⊢; exact K.isClosed_of_isOpen hKo
  have hKcomp : IsCompact (B.I.Kg g) := hKc.of_isClosed_subset hKcl hsub
  have h1K : (1 : B.I.Gf) ∈ B.I.Kg g := by rw [← hK]; exact K.one_mem
  have hKpos : B.μf (B.I.Kg g) ≠ 0 := (hKo.measure_pos B.μf ⟨1, h1K⟩).ne'
  have hKfin : B.μf (B.I.Kg g) ≠ ⊤ := hKcomp.measure_lt_top.ne
  have hKm : MeasurableSet (B.I.Kg g) := hKo.measurableSet
  set c : ℂ := (((B.μf (B.I.Kg g)).toReal : ℝ) : ℂ)⁻¹ with hc
  set e : B.I.Gf → ℂ := (B.I.Kg g).indicator fun _ => c with he
  have he0 : ∀ k, k ∉ B.I.Kg g → e k = 0 := fun k hk => Set.indicator_of_notMem hk _
  have heM : ∀ k, ‖e k‖ ≤ ‖c‖ := fun k => norm_indicator_le_norm_self _ _
  have hei : Integrable e B.μf := (integrable_indicator_iff hKm).2 (integrableOn_const hKfin)
  have he1 : ∫ k, e k ∂B.μf = 1 := by
    rw [he, integral_indicator_const _ hKm, hc, Complex.real_smul, Measure.real]
    exact mul_inv_cancel₀ (by exact_mod_cast ENNReal.toReal_ne_zero.2 ⟨hKpos, hKfin⟩)
  have hek : ∀ k ∈ B.I.Kg g, ∀ b, e (k * b) = e b := by
    intro k hk b
    have : k * b ∈ B.I.Kg g ↔ b ∈ B.I.Kg g := by
      rw [← hK] at hk ⊢; exact K.mul_mem_cancel_left hk
    by_cases hb : b ∈ B.I.Kg g
    · rw [he, Set.indicator_of_mem hb, Set.indicator_of_mem (this.2 hb)]
    · rw [he0 _ hb, he0 _ (fun h => hb (this.1 h))]
  have hacont : Continuous a := continuous_of_smoothInf B.I a ha
  have hai : Integrable a (muInf B.I) := hacont.integrable_of_hasCompactSupport hac
  obtain ⟨M, hM⟩ := hacont.bounded_above_of_compact_support hac
  have hφi : Integrable (fun p : B.I.GA => a p.1 * e p.2) (B.I.muA B.μf) := hai.mul_prod hei
  set m : ℕ := 2 * B.I.n ^ 2 * B.I.f with hm
  have hpos := (GlobalTheory.T.truncatedLeastLatticeSize_lipschitz_properties B.I hn).1

  have hloc : ∀ V : Set B.I.Ginf, IsCompact V → ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : B.I.L2 B.μf B.fund) (x : B.I.GA),
      IntegrableOn (fun p => B.I.ext y (x * p)) (V ×ˢ B.I.Kg g) (B.I.muA B.μf) ∧
      ∫ p in V ×ˢ B.I.Kg g, ‖B.I.ext y (x * p)‖ ∂(B.I.muA B.μf) ≤ C * (tau1 B.I x)⁻¹ ^ m * ‖y‖ := by
    intro V hV
    have hU : IsCompact (V ×ˢ B.I.Kg g) := hV.prod hKcomp
    obtain ⟨C, hC, hb⟩ := GlobalTheory.T.local_L2_bound_height B _ hn hU fun u hu => hsub hu.2
    refine ⟨Real.sqrt C * Real.sqrt (B.I.muA B.μf (V ×ˢ B.I.Kg g)).toReal, by positivity, fun y x => ?_⟩
    have hτ : 0 ≤ (tau1 B.I x)⁻¹ := inv_nonneg.2 (hpos x).le
    have hsq : (Real.sqrt C * (tau1 B.I x)⁻¹ ^ m * ‖y‖) ^ 2 =
        C * (tau1 B.I x)⁻¹ ^ (4 * B.I.n ^ 2 * B.I.f) * ‖y‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC, ← pow_mul, hm]
      congr 3; ring
    obtain ⟨h1, h2⟩ := integrableOn_of_sq (B.I.muA B.μf) _ hU.measure_lt_top.ne (fun p => B.I.ext y (x * p))
      ((hext y).2.comp_measurePreserving (measurePreserving_mul_left _ x))
      (Real.sqrt C * (tau1 B.I x)⁻¹ ^ m * ‖y‖) (by positivity) (by rw [hsq]; exact hb y x)
    exact ⟨h1, h2.trans (le_of_eq (by ring))⟩
  obtain ⟨C, hC, hb⟩ := hloc _ hac.isCompact
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  refine ⟨M * ‖c‖ * C, fun y hy T hT => ?_⟩
  set f : B.I.GA → ℂ := fun x => ∫ p, (a p.1 * e p.2) * B.I.ext y (x * p) ∂(B.I.muA B.μf) with hf
  have hmain : ∀ x, Integrable (fun p : B.I.GA => (a p.1 * e p.2) * B.I.ext y (x * p)) (B.I.muA B.μf) ∧
      ‖f x‖ ≤ M * ‖c‖ * C * (tau1 B.I x)⁻¹ ^ m * ‖y‖ := by
    intro x
    obtain ⟨h1, h2⟩ := integrable_mul_of_support (B.I.muA B.μf) (tsupport a ×ˢ B.I.Kg g)
      ((isClosed_tsupport a).measurableSet.prod hKm) _ (fun p : B.I.GA => a p.1 * e p.2) hφi.1 (M * ‖c‖)
      (fun p => by rw [norm_mul]; exact mul_le_mul (hM _) (heM _) (norm_nonneg _) hM0)
      (fun p hp => by
        by_cases h : p.2 ∈ B.I.Kg g
        · rw [image_eq_zero_of_notMem_tsupport (fun h' => hp ⟨h', h⟩), zero_mul]
        · rw [he0 _ h, mul_zero]) (hb y x).1
    refine ⟨h1, h2.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (hb y x).2 (by positivity)).trans (le_of_eq (by ring))
  have hright : ∀ k ∈ B.I.Kg g, ∀ x, f (x * (1, k)) = f x := fun k hk x =>
    conv_right_invariant (muInf B.I) B.μf a e (B.I.ext y) k (hek k hk) x
  have hsm : ∀ b, SmoothInf B.I (fun z => f (z, b)) ∧ Continuous fun z => f (z, b) := by
    intro b
    have e1 : (fun z => f (z, b)) = fun z =>
        ∫ p, (∫ k, e k * B.I.ext y ((1, b) * (p, k)) ∂B.μf) * a (z⁻¹ * p) ∂(muInf B.I) := by
      funext z
      exact conv_eq_partial (muInf B.I) B.μf a e (B.I.ext y) z b (hmain (z, b)).1
    rw [e1]
    refine GlobalTheory.T.smooth_continuous_convolution_realPointsUnitary B.I a _ ha hac ?_
    refine locallyIntegrable_partial (muInf B.I) B.μf (B.I.Kg g) hKm e hei.1 ‖c‖ heM he0
      (fun p => B.I.ext y ((1, b) * p)) fun V hV => ?_
    obtain ⟨C', -, hb'⟩ := hloc V hV
    exact (hb' y (1, b)).1
  refine ⟨f, ⟨fun γ hγ x => ?_, hright, fun b => ⟨(hsm b).1, ?_⟩⟩, ?_, fun x => (hmain x).2, ?_⟩
  · refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_mul_left (B.I.muA B.μf) x).quasiMeasurePreserving.ae (hext y).1] with p hp
    rw [mul_assoc γ, hp γ hγ]
  · refine ⟨M * ‖c‖ * C * (tau1 B.I (1, b))⁻¹ ^ m * ‖y‖, (m / B.I.f : ℝ), fun z => (hmain (z, b)).2.trans ?_⟩
    have h := inv_tau_le B.I hn (hsub h1K) m z b
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M * ‖c‖ * C * ‖y‖)
    linarith
  · refine continuous_of_open_invariant (B.I.Kg g) hKo h1K f (fun b => (hsm b).2) fun k hk z b => ?_
    simpa using hright k hk (z, b)
  · have hU : IsURep B.R := ⟨hR1, hmul, hnorm, hcont⟩
    obtain ⟨T', hT', -⟩ := hU.exists_isOpOf hφi
    have hTT : T y = T' y := by
      refine ext_inner_left ℂ fun u => ?_
      rw [hT.2, hT'.2]
      refine (weak_integral_fixed (muInf B.I) B.μf (fun p => B.R p y) (fun z => B.R (z, 1) y) a e he1
        (fun z k hk => ?_) u).symm
      have hk' : k ∈ B.I.Kg g := by by_contra h; exact hk (he0 k h)
      have : ((z, k) : B.I.GA) = (z, 1) * (1, k) := by simp
      rw [this, hmul, ContinuousLinearMap.mul_apply, hy k hk']
    rw [hTT]
    exact (GlobalTheory.T.rightConvolution_operator_ae_eq_integral_adelic B _ T' hT' y).2
end GlobalTheory.SmoothGrowth
