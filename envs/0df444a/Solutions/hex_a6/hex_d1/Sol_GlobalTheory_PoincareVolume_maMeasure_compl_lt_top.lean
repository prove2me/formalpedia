-- Prove2me | solution 1 for GlobalTheory.PoincareVolume.maMeasure_compl_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:01.971564+00:00
-- url     : https://prove2.me/submissions/27997764-358f-4b07-b895-91a97c5d1af1

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFiniteStatement
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpenStatement
import Definitions.hex_7c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereLocalIntegralStatement
import Definitions.hex_d4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBoundStatement
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDiscStatement
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFiniteStatement
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_9a.hex_22.Thm_GlobalTheory_T_log_singular_integrable_disc
import Theorems.hex_dc.hex_35.Thm_GlobalTheory_T_monge_ampere_density_bound
import Theorems.hex_ba.hex_9e.Thm_GlobalTheory_T_monge_ampere_local_integral
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_T_monge_ampere_measure_finite
import Theorems.hex_72.hex_b4.Thm_GlobalTheory_T_potential_smooth_on_open
import Theorems.hex_40.hex_d1.Thm_GlobalTheory_T_product_integral_finite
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
open GlobalTheory GlobalTheory.PoincareVolume
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
namespace GlobalTheory.PoincareVolume
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (P : LocPot X) {m : ℕ} (D : Fin m → Set X), IsOpen (⋃ i, D i)ᶜ → IsPotentialOn A (⋃ i, D i)ᶜ P → (∀ x : X, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0) → (∀ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ P z w ∧ formAt ψ P z w ≤ C * modelAt σ z w) → maMeasure A (fun _ => P) (⋃ i, D i)ᶜ < ⊤ := by
  intro e X _ _ _ _ _ A P m D hO hP hcen hcmp
  classical
  apply GlobalTheory.T.monge_ampere_measure_finite A (fun _ => P) _ hO
  intro j x hx
  obtain ⟨ψ, σ, had, hxs, hx0⟩ := hcen x
  obtain ⟨ρ, hρ, C, hC, hbd⟩ := hcmp ψ σ had
  have hcompat : IsCompatChart A ψ := had.1
  have htgt : Metric.ball (0 : Fin e → ℂ) 1 ⊆ ψ.target := had.2.1
  have h0t : (0 : Fin e → ℂ) ∈ ψ.target := by rw [← hx0]; exact ψ.map_source hxs
  have hsym0 : ψ.symm 0 = x := by rw [← hx0]; exact ψ.left_inv hxs
  have hcont : ContinuousAt ψ.symm 0 := ψ.continuousAt_symm h0t
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ε,
      ψ.symm z ∈ (A.chart j).source := by
    have hx' : ψ.symm 0 ∈ (A.chart j).source := by rw [hsym0]; exact hx
    have : ψ.symm ⁻¹' (A.chart j).source ∈ nhds (0 : Fin e → ℂ) :=
      hcont.preimage_mem_nhds ((A.chart j).open_source.mem_nhds hx')
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp this
    exact ⟨ε, hε, fun z hz => h hz⟩
  set r : ℝ := min (min ρ ε) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (lt_min hρ hε) (by norm_num)
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hballt : Metric.ball (0 : Fin e → ℂ) r ⊆ ψ.target :=
    (Metric.ball_subset_ball (by linarith)).trans htgt
  have hballs : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, ψ.symm z ∈ (A.chart j).source :=
    fun z hz => hεs z (Metric.ball_subset_ball hrε hz)
  refine ⟨ψ.symm '' Metric.ball 0 r,
    ψ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballt,
    ⟨0, Metric.mem_ball_self hr0, hsym0⟩, ?_⟩
  refine lt_of_le_of_lt (GlobalTheory.T.monge_ampere_local_integral A P _ ψ j r hO hP hcompat hballt hballs) ?_
  set B : Finset (Fin e) := Finset.univ.filter (fun k => ∃ i, σ i = some k) with hB
  set g : Fin e → ℂ → ℝ := fun k u => if k ∈ B then 1 / (‖u‖ ^ 2 * tOf u ^ 2) else 1 with hg
  have hg0 : ∀ k u, 0 ≤ g k u := by intro k u; simp only [hg]; split_ifs <;> positivity
  have hgm : ∀ k, Measurable (g k) := by
    intro k
    by_cases hk : k ∈ B
    · simp only [hg, hk, if_true]
      unfold tOf
      fun_prop
    · simp only [hg, hk, if_false]
      exact measurable_const
  set K : ℝ := (e.factorial : ℝ) * C ^ e with hK
  have hpt : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) r ∩ ψ.symm ⁻¹' (⋃ i, D i)ᶜ,
      ENNReal.ofReal (maDens (fun _ => P.φ (ψ.symm z) ∘ ψ.symm) z) ≤
        ENNReal.ofReal K * ∏ k, ENNReal.ofReal (g k (z k)) := by
    rintro z ⟨hz, hzO⟩
    have hzρ : z ∈ Metric.ball (0 : Fin e → ℂ) ρ := Metric.ball_subset_ball hrρ hz
    have hb := hbd z hzρ hzO
    have hsm := GlobalTheory.T.potential_smooth_on_open A P _ ψ z hO hP hcompat (hballt hz) hzO
    have hmodel : ∀ w, modelAt σ z w = ∑ k, g k (z k) * ‖w k‖ ^ 2 := by
      intro w; unfold modelAt; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg, hB, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> first | ring | (exfalso; tauto)
    have hmodel0 : ∀ w, 0 ≤ modelAt σ z w := fun w => by
      rw [hmodel]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hg0 k _) (by positivity)
    have hpi := Real.pi_pos
    have hlow : ∀ w, 0 ≤ levi (P.φ (ψ.symm z) ∘ ψ.symm) z w := by
      intro w
      have h2 : 0 ≤ formAt ψ P z w :=
        le_trans (mul_nonneg (inv_nonneg.2 hC.le) (hmodel0 w)) (hb w).1
      unfold formAt at h2
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h2
    have hup : ∀ w, levi (P.φ (ψ.symm z) ∘ ψ.symm) z w ≤
        ∑ k, (Real.pi / 2 * C * g k (z k)) * ‖w k‖ ^ 2 := by
      intro w
      have h1 := (hb w).2
      unfold formAt at h1
      rw [hmodel] at h1
      have hs : ∑ k, (Real.pi / 2 * C * g k (z k)) * ‖w k‖ ^ 2 =
          Real.pi / 2 * (C * ∑ k, g k (z k) * ‖w k‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs]
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ Real.pi / 2)
      calc levi (P.φ (ψ.symm z) ∘ ψ.symm) z w
          = Real.pi / 2 * (2 / Real.pi * levi (P.φ (ψ.symm z) ∘ ψ.symm) z w) := by
            field_simp
        _ ≤ _ := h3
    have hdet := GlobalTheory.T.monge_ampere_density_bound _ z _ hsm hlow hup
    have hprod : (e.factorial : ℝ) * (2 / Real.pi) ^ e * ∏ k, (Real.pi / 2 * C * g k (z k)) =
        K * ∏ k, g k (z k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK,
        mul_pow]
      have h2 : (2 / Real.pi) ^ e * (Real.pi / 2) ^ e = 1 := by
        rw [← mul_pow, div_mul_div_comm, mul_comm 2 Real.pi, div_self (by positivity), one_pow]
      linear_combination ((e.factorial : ℝ) * C ^ e * ∏ k, g k (z k)) * h2
    rw [hprod] at hdet
    calc ENNReal.ofReal (maDens (fun _ => P.φ (ψ.symm z) ∘ ψ.symm) z)
        ≤ ENNReal.ofReal (K * ∏ k, g k (z k)) := ENNReal.ofReal_le_ofReal hdet
      _ = ENNReal.ofReal K * ∏ k, ENNReal.ofReal (g k (z k)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun k _ => hg0 k _)]
  have hpm : Measurable fun z : Fin e → ℂ => ∏ k, ENNReal.ofReal (g k (z k)) :=
    Finset.measurable_prod _ fun k _ =>
      ENNReal.measurable_ofReal.comp ((hgm k).comp (measurable_pi_apply k))
  have hfin : ∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, ENNReal.ofReal (g k u) < ⊤ := by
    intro k
    by_cases hk : k ∈ B
    · simp only [hg, hk, if_true]
      exact GlobalTheory.T.log_singular_integrable_disc r hr2
    · simp only [hg, hk, if_false, ENNReal.ofReal_one, setLIntegral_const, one_mul]
      exact measure_ball_lt_top
  calc ∫⁻ z in Metric.ball 0 r ∩ ψ.symm ⁻¹' (⋃ i, D i)ᶜ,
        ENNReal.ofReal (maDens (fun _ => P.φ (ψ.symm z) ∘ ψ.symm) z)
      ≤ ∫⁻ z in Metric.ball 0 r ∩ ψ.symm ⁻¹' (⋃ i, D i)ᶜ,
        ENNReal.ofReal K * ∏ k, ENNReal.ofReal (g k (z k)) :=
        setLIntegral_mono (measurable_const.mul hpm) hpt
    _ ≤ ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ENNReal.ofReal K * ∏ k, ENNReal.ofReal (g k (z k)) :=
        lintegral_mono_set Set.inter_subset_left
    _ = ENNReal.ofReal K * ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, ENNReal.ofReal (g k (z k)) :=
        lintegral_const_mul _ hpm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (GlobalTheory.T.product_integral_finite r (fun k u => ENNReal.ofReal (g k u))
          (fun k => ENNReal.measurable_ofReal.comp (hgm k)) hfin)
end GlobalTheory.PoincareVolume
