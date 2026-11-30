-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.theta_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:14:39.023521+00:00
-- url     : https://prove2.me/submissions/6805a8e2-883e-4ce5-92d3-3e2d63e0c228

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_0a.hex_e2.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_countable_field
import Theorems.hex_14.hex_0f.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_card_places
import Theorems.hex_64.hex_11.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_posDef_lower_family
import Theorems.hex_15.hex_70.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_wt_bound
import Theorems.hex_76.hex_1e.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_phi_bound
import Theorems.hex_42.hex_83.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_fin
import Theorems.hex_74.hex_97.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_inf
import Theorems.hex_12.hex_66.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_term
import Theorems.hex_f8.hex_d6.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_term_le
import Theorems.hex_ea.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_add_le_mul_pow_of_sq_le_of_le_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_2f.Thm_Formalism_RankGapBounds_WeightedMeanData_phi_bound
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_Core_GaussianDyadic_gaussian_sum_of_counting
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], ∀ [MeasurableSpace (A F)] [BorelSpace (A F)], ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) (gf : Ω → Matrix ι ι (A F)) (gi : Ω → InfinitePlace F → Matrix ι ι ℝ), CountData M B ρ Pr gf gi → ∀ φ : (ι → A F) → ℂ, SB φ → ∀ κ t : ℝ, 0 < κ → 0 < t → ∃ C : ℝ, ∀ τ : InfinitePlace F → ℂ, (∀ w, t ≤ (τ w).im) → (∀ v w, κ * (τ w).im ≤ (τ v).im) → (∀ x, Measurable fun ω => thTerm B ρ P (gf ω) (gi ω) φ τ x) ∧ ENNReal.ofReal (wt M τ) * ∫⁻ ω, ∑' x : {x : ι → F // x ≠ 0}, ‖thTerm B ρ P (gf ω) (gi ω) φ τ x.1‖ₑ ∂Pr ≤ ENNReal.ofReal C := by
  intro F _ _ _ _ ι _ _ M B ρ P hQ Ω _ Pr gf gi hCD φ hφ κ t hκ ht
  obtain ⟨htr, -, -, -, -, hP, -⟩ := hQ
  obtain ⟨-, hgi, hgf, -, hcnt⟩ := hCD
  haveI : SecondCountableTopology (A F) := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.1
  haveI : Countable F := countable_field
  have hOh : MeasurableSet (Oh F) := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.1.measurableSet
  obtain ⟨C₀, hC₀, N, hN, hb, hs⟩ := phi_bound hφ
  obtain ⟨c, hc, hlow⟩ := posDef_lower_family P hP
  obtain ⟨Cc, hCc⟩ := hcnt N hN
  obtain ⟨C', hC'⟩ := GlobalTheory.CompanionTheory.SW.Core.GaussianDyadic.gaussian_sum_of_counting (Module.finrank ℚ F * M) (Real.pi * c) t Cc
    (mul_pos Real.pi_pos hc) ht
  have key := hC' {x : ι → F // x ≠ 0} Ω Pr
    (fun ω x => ‖(fun w => gi ω w *ᵥ fun j => ρ w (x.1 j) : InfinitePlace F → ι → ℝ)‖)
    (fun ω x => ∀ i, (N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x.1 j)) i ∈ Oh F)
    (fun x => continuous_norm.measurable.comp (measurable_inf hgi ρ x.1))
    (fun x => by
      have e : {ω | ∀ i, (N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x.1 j)) i ∈ Oh F} =
          ⋂ i, (fun ω => (N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x.1 j)) i) ⁻¹' Oh F := by
        ext ω
        simp
      rw [e]
      refine MeasurableSet.iInter fun i => ?_
      exact (((measurable_pi_apply i).comp (measurable_fin hgf x.1)).const_mul _) hOh)
    (fun ω x => norm_nonneg _)
    (fun R hR => by
      refine le_trans (le_of_eq ?_) ((hCc R hR).trans (le_of_eq ?_))
      · refine lintegral_congr fun ω => ?_
        unfold cnt
        refine tsum_congr fun x => ?_
        have hiff : (x ∈ {x : {x : ι → F // x ≠ 0} |
              (∀ i, (N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x.1 j)) i ∈ Oh F) ∧
              ‖(fun w => gi ω w *ᵥ fun j => ρ w (x.1 j) : InfinitePlace F → ι → ℝ)‖ ≤ R}) ↔
            (x.1 ∈ {x : ι → F |
              (∀ i v, ((N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x j)) i) v ∈
                v.adicCompletionIntegers F) ∧
              ∀ w, ‖gi ω w *ᵥ fun j => ρ w (x j)‖ ≤ R}) := by
          simp only [Set.mem_setOf_eq]
          rw [pi_norm_le_iff_of_nonneg hR.le]
          rfl
        by_cases h : x.1 ∈ {x : ι → F |
              (∀ i v, ((N : A F) * (gf ω *ᵥ fun j => algebraMap F (A F) (x j)) i) v ∈
                v.adicCompletionIntegers F) ∧
              ∀ w, ‖gi ω w *ᵥ fun j => ρ w (x j)‖ ≤ R}
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mp h'))]
      · congr 3
        ring_nf)
  refine ⟨C₀ * |C'| * Real.sqrt κ⁻¹ ^ (Module.finrank ℚ F * M), fun τ hτ hκτ => ?_⟩
  refine ⟨measurable_term B ρ P hgf hgi hφ τ, ?_⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min fun w => (τ w).im
  have ht' : t ≤ (τ v₀).im := hτ v₀
  have ht'pos : 0 < (τ v₀).im := ht.trans_le ht'
  have hk := key (τ v₀).im ht'
  have hterm : ∫⁻ ω, ∑' x : {x : ι → F // x ≠ 0}, ‖thTerm B ρ P (gf ω) (gi ω) φ τ x.1‖ₑ ∂Pr ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (C' * (Real.sqrt (τ v₀).im ^ (Module.finrank ℚ F * M))⁻¹) := by
    refine le_trans ?_ (mul_le_mul_right hk _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    refine (term_le B ρ P (gf ω) (gi ω) hC₀ hb hs τ hc ht'pos hlow hv₀ x).trans (le_of_eq ?_)
    congr 1
  have hw0 : 0 ≤ wt M τ := by
    unfold wt
    exact Finset.prod_nonneg fun w _ => by positivity
  have hwb : wt M τ ≤ Real.sqrt ((τ v₀).im / κ) ^ (Module.finrank ℚ F * M) := by
    rw [← card_places htr]
    refine wt_bound M τ (fun w => (ht.trans_le (hτ w)).le) fun w => ?_
    rw [le_div_iff₀' hκ]
    exact hκτ v₀ w
  calc ENNReal.ofReal (wt M τ) * ∫⁻ ω, ∑' x : {x : ι → F // x ≠ 0},
        ‖thTerm B ρ P (gf ω) (gi ω) φ τ x.1‖ₑ ∂Pr
      ≤ ENNReal.ofReal (wt M τ) * (ENNReal.ofReal C₀ *
          ENNReal.ofReal (C' * (Real.sqrt (τ v₀).im ^ (Module.finrank ℚ F * M))⁻¹)) :=
        mul_le_mul_right hterm _
    _ = ENNReal.ofReal (wt M τ * (C₀ *
          (C' * (Real.sqrt (τ v₀).im ^ (Module.finrank ℚ F * M))⁻¹))) := by
        rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_mul hC₀]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_mul_pow_of_sq_le_of_le_mul ht'pos hκ hC₀ hw0 hwb)
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
