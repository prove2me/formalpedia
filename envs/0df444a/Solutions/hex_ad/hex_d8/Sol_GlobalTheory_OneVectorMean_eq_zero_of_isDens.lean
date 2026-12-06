-- Prove2me | solution 1 for GlobalTheory.OneVectorMean.eq_zero_of_isDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:27.484981+00:00
-- url     : https://prove2.me/submissions/734b9958-4b19-498e-8a11-fbbc84602bfc

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_43.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSignStatement
import Definitions.hex_8f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnitStatement
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
import Theorems.hex_54.hex_1e.Thm_GlobalTheory_OneVectorMean_continuous_qEps
import Theorems.hex_5c.hex_c3.Thm_GlobalTheory_OneVectorMean_qEps_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_GaussMean_Density_continuous_qEps
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_65.hex_1b.Thm_GlobalTheory_UnitVectorStabEq_mem_iff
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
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
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct Pointwise Topology
noncomputable section
open GlobalTheory GlobalTheory.OneVectorMean
namespace GlobalTheory.OneVectorMean
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {φ : (Fin n → ℂ) → ℝ} {D : ℝ → ℝ} (hc : Continuous φ)
    (hK : HasCompactSupport φ) (h0 : ∀ y, 0 ≤ φ y) (hD : IsDens ε φ D) {β : ℝ} (hβ : β ≠ 0) (hz : D β = 0)
    {y₀ : Fin n → ℂ} (hy : qEps ε y₀ = β) : φ y₀ = 0 := by
  by_contra hne
  have hpos : 0 < φ y₀ := lt_of_le_of_ne (h0 _) (Ne.symm hne)
  set a := φ y₀ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hq := continuous_qEps ε
  have hnb : {p : ℝ × (Fin n → ℂ) | a < φ (p.1 • p.2)} ∈ 𝓝 ((1 : ℝ), y₀) :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp only [Set.mem_setOf_eq, one_smul]; linarith)
  obtain ⟨V, hV, U', hU', hVU⟩ := mem_nhds_prod_iff.1 hnb
  obtain ⟨ρ, hρ, hU⟩ := Metric.mem_nhds_iff.1 hU'
  set U := Metric.ball y₀ ρ
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using measure_ball_lt_top⟩
  let m : Measure ℝ := (volume.restrict U).map (qEps ε)
  let J : Set ℝ := (fun t => √(β / t)) ⁻¹' (V ∩ Set.Icc (1 / 2) 2) ∩ Metric.ball β 1
  have hJ : J ∈ 𝓝 β := by
    have : ContinuousAt (fun t => √(β / t)) β := by fun_prop (disch := exact hβ)
    refine Filter.inter_mem (this.preimage_mem_nhds ?_) (Metric.ball_mem_nhds _ one_pos)
    rw [div_self hβ, Real.sqrt_one]
    exact Filter.inter_mem hV (Icc_mem_nhds (by norm_num) (by norm_num))
  set d := Module.finrank ℝ (Fin n → ℂ)
  have hint : Integrable φ := hc.integrable_of_hasCompactSupport hK
  have hDc : ContinuousAt D β := hD.1.continuousAt (isOpen_ne.mem_nhds hβ)
  have key : ∀ c : NNReal, 0 < c → m J ≤ (c • volume : Measure ℝ) J := fun c hc0 => by
    refine (Besicovitch.vitaliFamily m).measure_le_of_frequently_le _ Measure.AbsolutelyContinuous.rfl J
      fun t ht => (Besicovitch.tendsto_filterAt m t).frequently (Filter.Eventually.frequently ?_)
    set e : ℝ := a * (1 / 2) ^ d * c / 4 with he
    have he0 : 0 < e := by positivity
    have h1 : {s | s ≠ 0 ∧ ‖D s‖ ≤ e} ∈ 𝓝 β :=
      Filter.inter_mem (isOpen_ne.mem_nhds hβ) (hDc.norm.eventually (eventually_le_nhds (by simpa [hz] using he0)))
    obtain ⟨δ₀, hδ₀, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ₀ / 4 by positivity)] with δ hδ
    obtain ⟨⟨hrV, hr1, hr2⟩, -⟩ := ht
    set r := √(β / t) with hr
    have hbt : 0 < β / t := Real.sqrt_pos.1 (by linarith)
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbt
    have hrr : r ^ 2 * t = β := by rw [hr, Real.sq_sqrt hbt.le]; field_simp
    have hsub : Metric.closedBall β (4 * δ) ⊆ {s | s ≠ 0 ∧ ‖D s‖ ≤ e} :=
      (Metric.closedBall_subset_closedBall (by linarith [hδ.2])).trans h2
    have h3 := hD.2 _ (isCompact_closedBall β (4 * δ)) fun s hs => (hsub hs).1
    have h4 : ∫ s in Metric.closedBall β (4 * δ), D s ≤ e * (2 * (4 * δ)) := by
      refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
        fun s hs => (hsub hs).2).trans_eq ?_)
      rw [Real.volume_real_closedBall (by linarith [hδ.1])]
    set A := qEps ε ⁻¹' Metric.closedBall t δ ∩ U
    set B := {y | qEps ε y ∈ Metric.closedBall β (4 * δ)}
    have h5 : r • A ⊆ {y | ENNReal.ofReal a ≤ ENNReal.ofReal (φ y)} ∩ B := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨ENNReal.ofReal_le_ofReal (hVU (Set.mk_mem_prod hrV (hU hy2))).le, ?_⟩
      change qEps ε (r • y) ∈ Metric.closedBall β (4 * δ)
      rw [qEps_smul, Metric.mem_closedBall, Real.dist_eq, ← hrr, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul (by change r ≤ 2 at hr2; change 1 / 2 ≤ r at hr1; nlinarith) hy1 (abs_nonneg _) (by norm_num)
    have h6 : ENNReal.ofReal (a * (1 / 2) ^ d) * volume A ≤
        ENNReal.ofReal (a * (1 / 2) ^ d) * (c * ENNReal.ofReal (2 * δ)) := by
      calc ENNReal.ofReal (a * (1 / 2) ^ d) * volume A ≤ ENNReal.ofReal a * volume (r • A) := by
            rw [Measure.addHaar_smul, ENNReal.ofReal_mul ha0.le, mul_assoc]
            gcongr
            exact (pow_le_pow_left₀ (by norm_num) hr1 _).trans (le_abs_self _)
        _ ≤ ENNReal.ofReal a * volume.restrict B {y | ENNReal.ofReal a ≤ ENNReal.ofReal (φ y)} := by
            exact mul_le_mul_right ((measure_mono h5).trans (Measure.le_restrict_apply _ _)) _
        _ ≤ ∫⁻ y in B, ENNReal.ofReal (φ y) := mul_meas_ge_le_lintegral hc.measurable.ennreal_ofReal _
        _ = ENNReal.ofReal (∫ y in B, φ y) :=
            (ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Filter.Eventually.of_forall h0)).symm
        _ ≤ ENNReal.ofReal (e * (2 * (4 * δ))) := ENNReal.ofReal_le_ofReal (h3 ▸ h4)
        _ = _ := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg, ← ENNReal.ofReal_mul (by positivity), he]
            congr 1
            ring
    have h7 : m (Metric.closedBall t δ) = volume A := by
      rw [Measure.map_apply hq.measurable measurableSet_closedBall,
        Measure.restrict_apply (hq.measurable measurableSet_closedBall)]
    change m (Metric.closedBall t δ) ≤ c * volume (Metric.closedBall t δ)
    rw [h7, Real.volume_closedBall]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h6
  have hfin : volume J ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hlim : Filter.Tendsto (fun c : NNReal => (c : ENNReal) * volume J) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto (0 : NNReal)) (Or.inr hfin)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hm0 : m J ≤ 0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  have hp : 0 < volume (qEps ε ⁻¹' J ∩ U) := Measure.measure_pos_of_mem_nhds _
    (Filter.inter_mem (hq.continuousAt.preimage_mem_nhds (hy ▸ hJ)) (Metric.ball_mem_nhds _ hρ))
  exact absurd ((Measure.le_restrict_apply _ _).trans ((Measure.le_map_apply hq.aemeasurable J).trans hm0)) hp.not_ge
end GlobalTheory.OneVectorMean
