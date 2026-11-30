-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:37:23.08724+00:00
-- url     : https://prove2.me/submissions/a889738a-470f-49c0-bfb8-2294de02f06c

import Definitions.hex_72.hex_8e.Def_Development_WeilBound_CoreStatements_ThetaDilations_OrbitAdelic
import Definitions.hex_60.hex_12.Def_Development_WeilBound_CoreStatements_ThetaDilations_ProdRho
import Definitions.hex_c2.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ReductionToSiegelDomainStatement
import Definitions.hex_11.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionModularityStatement
import Definitions.hex_2f.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionAutomorphyStatement
import Definitions.hex_ef.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionCuspExpansionStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_0e.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageIntegralFormulaStatement
import Definitions.hex_ff.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummableStatement
import Definitions.hex_ec.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_Bounded
import Theorems.hex_91.hex_52.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_good_ex
import Theorems.hex_f6.hex_3e.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_map_sum_sb
import Theorems.hex_36.hex_c8.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_orbit_adelic
import Theorems.hex_55.hex_a0.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_sb_ind
import Theorems.hex_58.hex_5f.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_sb_int
import Theorems.hex_21.hex_9a.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_sb_opU
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
import Theorems.hex_d4.hex_30.Thm_GlobalTheory_T_mobius_action_upper_half_plane
import Theorems.hex_c5.hex_d9.Thm_GlobalTheory_T_reduction_to_siegel_domain
import Theorems.hex_6d.hex_13.Thm_GlobalTheory_T_summable_norm_eiTerm_and_wt_mul_tsum_le
import Theorems.hex_34.hex_1e.Thm_GlobalTheory_T_theta_average_integral_formula
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_T_theta_function_automorphy
import Theorems.hex_79.hex_e5.Thm_GlobalTheory_T_theta_function_cusp_expansion
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_T_theta_function_modularity
import Theorems.hex_04.hex_2d.Thm_GlobalTheory_T_theta_series_summable
import Theorems.hex_3d.hex_f3.Thm_GlobalTheory_T_weighted_theta_average_le_of_countData
import Theorems.hex_68.hex_36.Thm_GlobalTheory_T_weil_representation_quadratic_datum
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
import Theorems.hex_44.hex_ac.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_good_ex
import Theorems.hex_bd.hex_ff.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_map_sum_sb
import Theorems.hex_6d.hex_44.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_orbit_adelic
import Theorems.hex_2e.hex_88.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_ind
import Theorems.hex_3f.hex_99.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_int
import Theorems.hex_15.hex_99.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_opU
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
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
set_option maxHeartbeats 400000
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F)), lf.IsAddHaarMeasure → lf (Oh F) = 1 → ∀ ψ : AddChar (A F) ℂ, IsStdChar F ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → 3 ≤ M → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) (gf : Ω → Matrix ι ι (A F)) (gi : Ω → InfinitePlace F → Matrix ι ι ℝ), CountData M B ρ Pr gf gi → ∀ φ : (ι → A F) → ℂ, SB φ → ∃ C : ℝ, ∀ τ : InfinitePlace F → ℂ, (∀ w, 0 < (τ w).im) → wt M τ * ‖((∫ ω, theta B ρ P (gf ω) (gi ω) φ τ ∂Pr) - eis ψ lf B ρ P φ τ)‖ ≤ C := by
  intro F _ _ _ _ lf hlf h1 ψ hψ ι _ _ M B ρ P hQ hM Ω _ Pr gf gi hC φ hφ
  have H := GlobalTheory.T.weil_representation_quadratic_datum F lf hlf h1 ψ hψ ι B hQ.2.2.1 hQ.2.2.2.1
  have hO := hC.2.2.2.1
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : ((ι → A F) → ℂ) → (InfinitePlace F → ℂ) → ℂ, ∀ φ τ,
    𝒟 φ τ = (∫ ω, theta B ρ P (gf ω) (gi ω) φ τ ∂Pr) - eis ψ lf B ρ P φ τ := ⟨_, fun _ _ => rfl⟩
  have hUD := fun ω => GlobalTheory.T.theta_function_modularity F ψ hψ ι M B ρ P hQ _ _ (hO ω)
  have hei := GlobalTheory.T.theta_function_cusp_expansion F lf hlf h1 ψ hψ ι M B ρ P hQ hM
  have heb := GlobalTheory.T.summable_norm_eiTerm_and_wt_mul_tsum_le F lf hlf h1 ψ hψ ι M B ρ P hQ hM
  have hti := GlobalTheory.T.theta_average_integral_formula F lf hlf h1 ψ hψ ι M B ρ P hQ Ω Pr gf gi hC
  have hsm : ∀ φ τ, SB φ → (∀ w, 0 < (τ w).im) → ∀ c : ℂ, 𝒟 (c • φ) τ = c * 𝒟 φ τ := fun φ τ hφ hτ c => by
    simp only [h𝒟, fun ω => (hUD ω φ τ).2.2 c, (hei φ hφ τ hτ).2.2.2 c, integral_const_mul, mul_sub]
  have good := good_ex hlf h1 hψ hQ (𝒟 := 𝒟) fun φ τ hφ hτ =>
    ⟨fun b => by simp only [h𝒟, fun ω => (hUD ω φ τ).1 b, (hei φ hφ τ hτ).1 b],
      fun a ha => by simp only [h𝒟, fun ω => (hUD ω φ τ).2.1 a ha, (hei φ hφ τ hτ).2.1 a ha],
      by simp only [h𝒟, mul_sub, ← integral_const_mul, (hei φ hφ τ hτ).2.2.1,
        fun ω => GlobalTheory.T.theta_function_automorphy F lf hlf h1 ψ hψ ι M B ρ P hQ _ _ (hO ω) φ hφ τ hτ], hsm φ τ hφ hτ⟩
  have hadd : ∀ τ, (∀ w, 0 < (τ w).im) → ∀ φ φ', SB φ → SB φ' → 𝒟 (φ + φ') τ = 𝒟 φ τ + 𝒟 φ' τ := by
    intro τ hτ φ φ' hφ hφ'
    obtain ⟨w₀, hw₀⟩ := Finite.exists_min fun w => (τ w).im
    have e1 : ∀ ω, theta B ρ P (gf ω) (gi ω) (φ + φ') τ =
        theta B ρ P (gf ω) (gi ω) φ τ + theta B ρ P (gf ω) (gi ω) φ' τ := fun ω => by
      have hs := (GlobalTheory.T.theta_series_summable F ι M B ρ P hQ _ _ (hO ω) τ hτ).1
      rw [theta, theta, theta, ← (hs φ hφ).of_norm.tsum_add (hs φ' hφ').of_norm]
      simp only [thTerm, Pi.add_apply, add_mul]
    have e2 : ∀ b, eiTerm ψ lf B ρ P (φ + φ') τ b = eiTerm ψ lf B ρ P φ τ b + eiTerm ψ lf B ρ P φ' τ b := fun b => by
      rw [eiTerm, eiTerm, eiTerm, ← add_mul, fstar, fstar, fstar,
        ← integral_add (sb_int H.2.2.2.2.2 (sb_opU H _ hφ)) (sb_int H.2.2.2.2.2 (sb_opU H _ hφ'))]
      simp only [opU, Pi.add_apply, mul_add]
    obtain ⟨_, s1⟩ := heb φ hφ _ (hτ w₀)
    obtain ⟨_, s2⟩ := heb φ' hφ' _ (hτ w₀)
    simp only [h𝒟, e1, eis, e2, Pi.add_apply, integral_add (hti φ τ hφ hτ).1 (hti φ' τ hφ' hτ).1,
      (s1 τ hw₀).1.of_norm.tsum_add (s2 τ hw₀).1.of_norm]
    ring
  obtain ⟨S, κ, t, hκ, ht, hred⟩ := GlobalTheory.T.reduction_to_siegel_domain F hQ.1 ρ hQ.2.2.2.2.1
  have hwt : ∀ τ : InfinitePlace F → ℂ, 0 ≤ wt M τ := fun τ => Finset.prod_nonneg fun _ _ => by positivity
  have hS : ∀ φ, SB φ → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : InfinitePlace F → ℂ, (∀ w, t ≤ (τ w).im) →
      (∀ v w, κ * (τ w).im ≤ (τ v).im) → wt M τ * ‖𝒟 φ τ‖ ≤ C := fun φ hφ => by
    obtain ⟨C₁, b1⟩ := GlobalTheory.T.weighted_theta_average_le_of_countData F ι M B ρ P hQ Ω Pr gf gi hC φ hφ κ t hκ ht
    obtain ⟨C₂, b2⟩ := heb φ hφ t ht
    refine ⟨|C₁| + |C₂|, by positivity, fun τ h2 h3 => ?_⟩
    have hτ : ∀ w, 0 < (τ w).im := fun w => ht.trans_le (h2 w)
    have h4 := (mul_le_mul_right (hti φ τ hφ hτ).2 _).trans (b1 τ h2 h3).2
    rw [← ENNReal.ofReal_mul (hwt τ)] at h4
    have h5 := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg C₁)).1 (h4.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    have h6 : ‖𝒟 φ τ‖ ≤ ‖(∫ ω, theta B ρ P (gf ω) (gi ω) φ τ ∂Pr) - φ 0‖ + ∑' b, ‖eiTerm ψ lf B ρ P φ τ b‖ := by
      simp only [h𝒟, eis, ← sub_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_tsum_le_tsum_norm (b2 τ h2).1))
    refine (mul_le_mul_of_nonneg_left h6 (hwt τ)).trans ?_
    rw [mul_add]
    exact add_le_add h5 ((b2 τ h2).2.trans (le_abs_self _))
  choose T hT1 hT2 using good
  obtain ⟨L, s, C₀, hL, horb⟩ := orbit_adelic H hφ
  have := H.2.2.2.2.2.1
  have := H.2.2.2.2.2.2.1
  choose C hC0 hCb using fun (r : SL(2, F)) (a : ι → A F) => hS _ ((hT1 r).1 _ (sb_ind a hL))
  refine ⟨∑ r ∈ S, ∑ a ∈ s, |C₀| * C r a, fun τ hτ => ?_⟩
  rw [← h𝒟]
  obtain ⟨r, hr, k, hk, h2, h3⟩ := hred τ hτ
  have hmob := GlobalTheory.T.mobius_action_upper_half_plane F ρ τ hτ
  obtain ⟨-, c, hc, e⟩ := horb (Matrix.SpecialLinearGroup.map (algebraMap F (A F)) k) (fun i j => ((GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.2.2.1 (k i j)).2 (hk i j)) _ (hT1 k)
  have hτ' : ∀ w, 0 < (mob ρ (r * k) τ w).im := fun w => (hmob.1 _ w).2
  rw [← hT2 k φ τ hφ hτ, ← hT2 r _ _ ((hT1 k).1 φ hφ) fun w => (hmob.1 k w).2, ← hmob.2.1, e,
    map_sum_sb (hT1 r).2.2.1 (hT1 r).2.2.2.1 s c fun a => sb_ind a hL]
  have e2 := congrFun (map_sum_sb (T := fun φ _ => 𝒟 φ (mob ρ (r * k) τ))
    (fun φ φ' h h' => funext fun _ => hadd _ hτ' φ φ' h h') (fun c φ h => funext fun _ => hsm φ _ h hτ' c) s c
    fun a => (hT1 r).1 _ (sb_ind a hL)) 0
  rw [e2, Finset.sum_apply]
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ a ∈ s, |C₀| * C r a)
    (fun r _ => Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hC0 r a)) hr)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hwt _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_left_comm]
  exact mul_le_mul ((hc a).trans (le_abs_self _)) (hCb r a _ h2 h3) (mul_nonneg (hwt _) (norm_nonneg _)) (abs_nonneg _)
end PositivityTheory.PlacePermOperatorBicommutantSpan
