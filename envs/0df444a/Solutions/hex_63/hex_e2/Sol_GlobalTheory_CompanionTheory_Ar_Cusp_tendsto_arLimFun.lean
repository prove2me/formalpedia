-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.tendsto_arLimFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:42:34.170167+00:00
-- url     : https://prove2.me/submissions/b50d7109-4d0d-4d10-9edd-2b41f101bea8

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_d7.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberMetricChangeStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_36.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousMetricRatioStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_27.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformlyStatement
import Definitions.hex_03.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnAtlasContinuousStatement
import Definitions.hex_bf.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimitStatement
import Definitions.hex_1e.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightComparisonBetweenModels
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_tuo_const
import Theorems.hex_bd.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_mem_Xo_of_proj_mem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_congr
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_sub
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_c4.hex_b8.Thm_GlobalTheory_T_exists_continuous_metric_ratio
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_T_exists_positive_potential_dominating
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_T_intersection_number_metric_change
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_T_local_holomorphic_section_of_potential
import Theorems.hex_37.hex_b0.Thm_GlobalTheory_T_mixed_integral_tendsto_off_divisor
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_T_regularized_hodge_height_limit
import Theorems.hex_2f.hex_27.Thm_GlobalTheory_T_regularized_hodge_metric_smooth
import Theorems.hex_41.hex_5a.Thm_GlobalTheory_T_regularized_weight_psh_and_bounds
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_T_regularized_weight_tendsto_C2
import Theorems.hex_9e.hex_b4.Thm_GlobalTheory_T_regularized_weight_tendsto_uniformly
import Theorems.hex_2a.hex_da.Thm_GlobalTheory_T_smooth_on_atlas_continuous
import Theorems.hex_74.hex_11.Thm_GlobalTheory_T_vertical_hodge_metric_log_formula
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution (hLoc : ReciprocityTheory.ChartRestriction.G.AI.I2.MetricLocalStatement) {Hd : HodgeData D} {M : XModel D}
    (S : LogLogRegularisationSetting M D.Xo (muLine Hd)) (hS : S.IsTied) (B : ℕ) (hII : IsFullIntersectionSystem II)
    (Nb : HermLine J) (hNb : IsSmoothHerm Nb) (hNa : Nb.a = muTwDeg Hd B) :
    Tendsto (arLimFun Hd S B) (𝓝[>] 0) (𝓝 (limTop Hd B Nb)) := by
  obtain ⟨Pn, hPn, hPnS⟩ := GlobalTheory.T.local_holomorphic_section_of_potential K J (mCoordIdeal D.y) D.n M Nb hNb
  obtain ⟨Θ, hΘ, hΘp, hΘN⟩ := GlobalTheory.T.exists_positive_potential_dominating K J II Ψ Ω W D M Pn hPn
  obtain ⟨-, ⟨C₁, hC₁⟩, hpsh⟩ := GlobalTheory.T.regularized_weight_psh_and_bounds K J (mCoordIdeal D.y) D.n M D.Xo (muLine Hd) S Θ hS hΘ hΘp
  obtain ⟨κ, hκc, hκ⟩ := GlobalTheory.T.exists_continuous_metric_ratio K J II Ψ Ω W D Hd M S B Nb hNb hNa
  obtain ⟨Bκ, hBκ⟩ : ∃ b : ℝ, ∀ x, |κ x| ≤ b := by
    obtain ⟨b, hb⟩ := (isCompact_univ.image hκc).isBounded.exists_norm_le
    exact ⟨b, fun x => hb _ ⟨x, Set.mem_univ _, rfl⟩⟩
  obtain ⟨hYo, hYnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties D.n M.Xc M.atlas S.R
  have hph := S.R.ph_smooth

  set Cc : ℝ := |C₁| + |S.R.Clog| + |Bκ| + 1 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  have hlogr : ∀ x ∈ S.R.Yo, 0 ≤ Real.log (S.R.r x) := fun x hx => Real.log_nonneg (S.R.one_le_r x hx)

  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), M.atlas.Smooth (S.regWeight t) ∧
      ∀ x ∈ S.R.Yo, |S.regWeight t x| ≤ |C₁| + |S.R.Clog| * Real.log (S.R.r x) ∧ S.regWeight t x ≤ |C₁| := by
    filter_upwards [hC₁] with t ht
    refine ⟨ht.1, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := ht.2 x hx
    have h3 := S.R.ph_ge x hx
    have h4 : -(|S.R.Clog| * Real.log (S.R.r x)) ≤ -S.R.Clog * Real.log (S.R.r x) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self S.R.Clog) (hlogr x hx)
      linarith
    have h5 : C₁ ≤ |C₁| := le_abs_self _
    have h6 : 0 ≤ |S.R.Clog| * Real.log (S.R.r x) := mul_nonneg (abs_nonneg _) (hlogr x hx)
    have h7 : 0 ≤ |C₁| := abs_nonneg _
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  set G : M.Xc → ℝ := S.R.Yo.indicator fun x => κ x - S.R.ph x with hG
  set GT : ℝ → M.Xc → ℝ := fun t x => κ x - S.regWeight t x with hGT
  have hconv : ∀ i : ℕ, MIntegrable M.atlas (positionPot S.R.th Pn S.R.ph i) G ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), MIntegrable M.atlas (positionPot S.R.th Pn (S.regWeight t) i) (GT t)) ∧
      Tendsto (fun t => mInt M.atlas (positionPot S.R.th Pn (S.regWeight t) i) (GT t)) (𝓝[>] 0)
        (𝓝 (mInt M.atlas (positionPot S.R.th Pn S.R.ph i) G)) := by
    intro i
    refine GlobalTheory.T.mixed_integral_tendsto_off_divisor D.n M.Xc M.atlas S.R Θ hΘ hΘp
      (fun j : Fin D.n => if (j : ℕ) < i then S.R.th else Pn)
      (fun j : Fin D.n => if (j : ℕ) < i then S.R.ph else fun _ => 0)
      (fun (j : Fin D.n) t => if (j : ℕ) < i then S.regWeight t else fun _ => 0) G GT Cc
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      by_cases h : (j : ℕ) < i
      · simpa [h] using S.R.th_pot
      · simpa [h] using hPn
    · intro j
      by_cases h : (j : ℕ) < i
      · simpa [h] using hph
      · simp only [h, if_false]
        intro j'
        exact contDiffOn_const
    · have h1 := hpsh 1 one_pos
      filter_upwards [hbd, h1] with t ht ht1 j
      by_cases h : (j : ℕ) < i
      · simp only [h, if_true]
        refine ⟨ht.1, ?_, fun x hx => ?_⟩
        · have : Θ.rsmul 1 = Θ := by
            cases Θ
            simp [LocPot.rsmul]
          rwa [this] at ht1
        · obtain ⟨h2, h3⟩ := ht.2 x hx
          have hL := hlogr x hx
          have h4 : |S.R.Clog| * Real.log (S.R.r x) ≤ Cc * Real.log (S.R.r x) :=
            mul_le_mul_of_nonneg_right (by rw [hCc]; linarith [abs_nonneg C₁, abs_nonneg Bκ]) hL
          have h5 : |C₁| ≤ Cc := by rw [hCc]; linarith [abs_nonneg S.R.Clog, abs_nonneg Bκ]
          exact ⟨by linarith, by linarith⟩
      · simp only [h, if_false]
        refine ⟨fun j' => contDiffOn_const, hΘN, fun x hx => ?_⟩
        have hL := hlogr x hx
        have := mul_nonneg hCc0 hL
        simp only [abs_zero]
        exact ⟨by linarith, hCc0⟩
    · intro j k K' hK' hK'c
      by_cases h : (j : ℕ) < i
      · simp only [h, if_true]
        exact GlobalTheory.T.regularized_weight_tendsto_C2 K J (mCoordIdeal D.y) D.n M D.Xo (muLine Hd) S hS k K' hK' hK'c
      · simp only [h, if_false]
        exact ⟨tuo_const _ _ _, tuo_const _ _ _, tuo_const _ _ _⟩
    · filter_upwards [hbd] with t ht
      refine ⟨?_, fun x hx => ?_⟩
      · letI : MeasurableSpace M.Xc := borel M.Xc
        haveI : BorelSpace M.Xc := ⟨rfl⟩
        have hc : Continuous (GT t) := hκc.sub (GlobalTheory.T.smooth_on_atlas_continuous D.n M.Xc M.atlas _ ht.1)
        exact hc.measurable.indicator hYo.measurableSet
      · obtain ⟨h2, -⟩ := ht.2 x hx
        have hL := hlogr x hx
        have h4 : |S.R.Clog| * Real.log (S.R.r x) ≤ Cc * Real.log (S.R.r x) :=
          mul_le_mul_of_nonneg_right (by rw [hCc]; linarith [abs_nonneg C₁, abs_nonneg Bκ]) hL
        have h5 : |C₁| + |κ x| ≤ Cc := by
          have := hBκ x
          have h6 := le_abs_self Bκ
          rw [hCc]; linarith [abs_nonneg S.R.Clog]
        have h7 : |GT t x| ≤ |κ x| + |S.regWeight t x| := abs_sub _ _
        linarith
    · intro K' hK' hK'c
      have hu := GlobalTheory.T.regularized_weight_tendsto_uniformly K J (mCoordIdeal D.y) D.n M D.Xo (muLine Hd) S hS K' hK' hK'c
      have hu2 : TendstoUniformlyOn GT (fun x => κ x - S.R.ph x) (𝓝[>] 0) K' := by
        rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
        intro ε hε
        filter_upwards [hu ε hε] with t ht x hx
        have := ht x hx
        simp only [hGT, Real.dist_eq] at this ⊢
        rwa [show κ x - S.R.ph x - (κ x - S.regWeight t x) = -(S.R.ph x - S.regWeight t x) by ring, abs_neg]
      exact hu2.congr_right fun x hx => by simp [hG, Set.indicator_of_mem (hK' hx)]

  have hmeasT : ∀ t, M.atlas.Smooth (S.regWeight t) → ∀ j, AEStronglyMeasurable (GT t ∘ (M.atlas.chart j).symm)
      (volume.restrict (M.atlas.chart j).target) := by
    intro t ht j
    have hc : Continuous (GT t) := hκc.sub (GlobalTheory.T.smooth_on_atlas_continuous D.n M.Xc M.atlas _ ht)
    exact (hc.comp_continuousOn (M.atlas.chart j).continuousOn_symm).aestronglyMeasurable
      (M.atlas.chart j).open_target.measurableSet
  have hmeasG : ∀ j, AEStronglyMeasurable (G ∘ (M.atlas.chart j).symm)
      (volume.restrict (M.atlas.chart j).target) := by
    intro j
    set V : Set (Fin D.n → ℂ) := (M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' S.R.Yo with hV
    have hVo : IsOpen V := (M.atlas.chart j).continuousOn_symm.isOpen_inter_preimage
      (M.atlas.chart j).open_target hYo
    have hF : ContinuousOn (fun y => κ ((M.atlas.chart j).symm y) - S.R.ph ((M.atlas.chart j).symm y)) V := by
      refine ContinuousOn.sub ?_ (hph j).continuousOn
      exact hκc.comp_continuousOn ((M.atlas.chart j).continuousOn_symm.mono Set.inter_subset_left)
    have h1 : AEStronglyMeasurable (V.indicator fun y => κ ((M.atlas.chart j).symm y) -
        S.R.ph ((M.atlas.chart j).symm y)) volume :=
      (aestronglyMeasurable_indicator_iff hVo.measurableSet).2 (hF.aestronglyMeasurable hVo.measurableSet)
    refine (h1.mono_measure Measure.restrict_le_self).congr ?_
    refine (ae_restrict_iff' (M.atlas.chart j).open_target.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
    by_cases hyY : (M.atlas.chart j).symm y ∈ S.R.Yo
    · have hyV : y ∈ V := ⟨hy, hyY⟩
      simp [hG, Set.indicator_of_mem hyY, Set.indicator_of_mem hyV]
    · have hyV : y ∉ V := fun h => hyY h.2
      simp [hG, Set.indicator_of_notMem hyY, Set.indicator_of_notMem hyV]

  have hwl : ∀ i, ptsIntegral (mCoordIdeal D.y)
      (pot fun j : Fin D.n => if (j : ℕ) < i then muVert Hd B else Nb)
      (fun z => Real.log (Nb.h z) - Real.log ((muVert Hd B).h z)) =
      mInt M.atlas (positionPot S.R.th Pn S.R.ph i) G := by
    intro i
    refine GlobalTheory.T.regularized_hodge_height_limit K J II Ψ Ω W D Hd M S B Nb (muVert Hd B) Pn i S.R.ph G _ hPn hPnS hph ?_ ?_ hmeasG (hconv i).1
    · intro z hz hY
      have h1 := S.ph_eq z ⟨mem_Xo_of_proj_mem S hz hY, hz⟩ hY
      rw [GlobalTheory.T.vertical_hodge_metric_log_formula K J II Ψ Ω W D Hd B z hz, h1]
      ring
    · intro z hz hY
      have h1 := S.ph_eq z ⟨mem_Xo_of_proj_mem S hz hY, hz⟩ hY
      have h2 := GlobalTheory.T.vertical_hodge_metric_log_formula K J II Ψ Ω W D Hd B z hz
      have h3 := hκ z hz
      simp only [hG, Set.indicator_of_mem hY]
      rw [h1, h2, h3]
      ring
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      II K J (mCoordIdeal D.y) (D.n + 1) (fun _ => Nb) - ∑ i ∈ Finset.range (D.n + 1),
        mInt M.atlas (positionPot S.R.th Pn (S.regWeight t) i) (GT t) = arLimFun Hd S B t := by
    have hint : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (D.n + 1),
        MIntegrable M.atlas (positionPot S.R.th Pn (S.regWeight t) i) (GT t) :=
      (Filter.eventually_all_finset _).2 fun i _ => (hconv i).2.1
    filter_upwards [GlobalTheory.T.regularized_hodge_metric_smooth K J II Ψ Ω W D Hd M S B hS, hbd, hint] with t hsp hb hi
    obtain ⟨hsm, hdeg, hlog⟩ := hsp
    have hT := GlobalTheory.T.intersection_number_metric_change hLoc K J II (mCoordIdeal D.y) D.n Nb (muReg Hd S B t) hII D.arith hNb hsm
      (hdeg.trans hNa.symm)
    rw [arLimFun, hT]
    congr 1
    refine Finset.sum_congr rfl fun i hi' => ?_
    refine (GlobalTheory.T.regularized_hodge_height_limit K J II Ψ Ω W D Hd M S B Nb (muReg Hd S B t) Pn i (S.regWeight t) (GT t) _ hPn hPnS
      (fun j => (hb.1 j).mono fun y hy => ⟨hy.1, Set.mem_univ _⟩) ?_ ?_ (hmeasT t hb.1) (hi i hi')).symm
    · intro z hz _
      exact hlog z hz
    · intro z hz _
      simp only [hGT]
      rw [hlog z hz, hκ z hz]
      ring
  have hlim : Tendsto (fun t => II K J (mCoordIdeal D.y) (D.n + 1) (fun _ => Nb) -
      ∑ i ∈ Finset.range (D.n + 1), mInt M.atlas (positionPot S.R.th Pn (S.regWeight t) i) (GT t))
      (𝓝[>] 0) (𝓝 (limTop Hd B Nb)) := by
    rw [limTop]
    simp only [hwl]
    exact tendsto_const_nhds.sub (tendsto_finset_sum _ fun i _ => (hconv i).2.2)
  exact hlim.congr' hev
end GlobalTheory.CompanionTheory.Ar.Cusp
