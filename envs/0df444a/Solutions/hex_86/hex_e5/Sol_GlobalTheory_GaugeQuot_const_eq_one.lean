-- Prove2me | solution 1 for GlobalTheory.GaugeQuot.const_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:08.018343+00:00
-- url     : https://prove2.me/submissions/bf98b864-1941-48b1-999a-b9249d217b98

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_f8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasure
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Definitions.hex_4e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliser
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizer
import Definitions.hex_2d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlock
import Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuousStatement
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsDistSectionMulBlockStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PolarSqCompareStatement
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BallVolSuccSqStatement
import Definitions.hex_1f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralGaussianHermitianNormFibreEqDerivStatement
import Definitions.hex_04.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSignatureBlocksOfVectorAndFrameStatement
import Definitions.hex_f1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockPerpEmbeddingOfDiagonalFrameStatement
import Definitions.hex_cc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeTransportBlockModelStatement
import Definitions.hex_ba.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureQuotientUnitaryJVectorStabiliser
import Theorems.hex_97.hex_91.Thm_GlobalTheory_GaugeQuot_tanBall_ne
import Theorems.hex_8c.hex_79.Thm_GlobalTheory_GaugeQuot_tendsto_fibSq
import Theorems.hex_76.hex_db.Thm_GlobalTheory_GaugeQuot_ptSq_act_le
import Theorems.hex_a7.hex_3c.Thm_GlobalTheory_GaugeQuot_tendsto_sq_pos
import Theorems.hex_44.hex_06.Thm_GlobalTheory_GaugeQuot_tendsto_of_sq
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_GaugeQuot_ballVol_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f0.hex_77.Thm_GlobalTheory_CompactDualQuot_card_eq
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_cc.hex_fd.Thm_GlobalTheory_GaugeQuot_ballVol_mul
import Theorems.hex_ab.hex_7b.Thm_GlobalTheory_GaugeQuot_ballVol_ne_top
import Theorems.hex_0a.hex_62.Thm_GlobalTheory_GaugeQuot_ballVol_ne_zero
import Theorems.hex_fc.hex_2b.Thm_GlobalTheory_GaugeQuot_continuous_hsDist
import Theorems.hex_14.hex_22.Thm_GlobalTheory_GaugeQuot_continuous_ptSq
import Theorems.hex_02.hex_50.Thm_GlobalTheory_GaugeQuot_continuous_tanSq
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_GaugeQuot_hsDist_nonneg
import Theorems.hex_86.hex_af.Thm_GlobalTheory_GaugeQuot_ptSq_nonneg
import Theorems.hex_9f.hex_00.Thm_GlobalTheory_GaugeQuot_tanSq_nonneg
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_RealPlaceCompare_act_mul
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf
import Theorems.hex_21.hex_db.Thm_GlobalTheory_SublevelDensity_tendsto_prod_density
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_T_ballVol_succ_sq_eq_pow_mul_prod
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_T_hermitianNormFibreMeasure_finite_invariant
import Theorems.hex_16.hex_9e.Thm_GlobalTheory_T_ptSq_add_hsDist_comparable_hsDist_mul
import Theorems.hex_2a.hex_da.Thm_GlobalTheory_TangentSection_exists_tangent_section
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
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


section
noncomputable section
namespace GlobalTheory.GaugeQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
  GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
private lemma indicator_one_le_indicator_one_of_imp {α β : Type*} {S : Set α} {T : Set β} {a : α} {b : β}
    (h : a ∈ S → b ∈ T) : S.indicator (1 : α → ℝ≥0∞) a ≤ T.indicator 1 b := by
  by_cases ha : a ∈ S
  · simp [ha, h ha]
  · simp [ha]
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.GaussMean
end GlobalTheory.GaugeQuot
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
  GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.GaugeQuot
theorem _root_.solution (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (he : SignCompat e)
    {fib : ℝ → Measure (Sp P Q)} (hf : IsDxDq fib) (j : UpqT P' Q' →* UpqT P Q)
    (hj : IsBlockEmb e j) (hjc : Continuous j) (hjs : ∀ g, act (j g) (baseVec e) = baseVec e)
    {μ : Measure (UpqT P Q)} {μ' : Measure (UpqT P' Q')} [μ'.IsHaarMeasure]
    (h : HasEuclDensity μ) (h' : HasEuclDensity μ')
    (κ : ℝ≥0) (hκ : ∀ s : Sp P Q → UpqT P Q, IsSection (sg (e none)) (baseVec e) s →
      ∀ f : UpqT P Q → ℝ≥0∞, Measurable f →
        ∫⁻ y, (∫⁻ g', f (s y * j g') ∂μ') ∂(fib (sg (e none))) = κ * ∫⁻ g, f g ∂μ) :
    (κ : ℝ≥0∞) = 1 := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P' Q'
  have := i1; have := i2; have := i3; have := i4; have := i5
  have := k1; have := k2; have := k3; have := k4; have := k5
  have hβ : sg (e none) ≠ 0 := sg_ne_zero _
  have := (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant P Q fib (sg (e none)) hf hβ).1
  obtain ⟨σ, hσ, hσ2⟩ := GlobalTheory.TangentSection.exists_tangent_section P Q P' Q' e
  have hS : ∀ r : ℝ, MeasurableSet {g : UpqT P Q | hsDist g < r ^ 2} := fun r =>
    measurableSet_lt continuous_hsDist.measurable measurable_const
  have hTm : ∀ ρ : ℝ, MeasurableSet {p : Sp P Q × UpqT P' Q' | ptSq e p.1 + hsDist p.2 < ρ} :=
    fun ρ => measurableSet_lt (((continuous_ptSq e).measurable.comp measurable_fst).add
      (continuous_hsDist.measurable.comp measurable_snd)) measurable_const
  have hL : ∀ r : ℝ, ∫⁻ y, (∫⁻ g', {g : UpqT P Q | hsDist g < r ^ 2}.indicator 1 (σ y * j g') ∂μ')
      ∂(fib (sg (e none))) = κ * μ {g | hsDist g < r ^ 2} := by
    intro r
    rw [← lintegral_indicator_one (hS r)]
    exact hκ σ hσ _ (measurable_one.indicator (hS r))
  have ne1 : ∀ y : Sp P Q, ptSq e y < 1 → y (e none) ≠ -1 := by
    intro y hy h1
    have hs : 0 ≤ ∑ i, ‖y (e (some i))‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    unfold ptSq at hy
    rw [h1, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg] at hy
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at hy
    nlinarith
  have hd1 : Tendsto (fun ρ : ℝ => fib (sg (e none)) {y | ptSq e y < ρ} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < ρ}) (𝓝[>] 0)
      (𝓝 ((2 : ℝ≥0∞) ^ (P' + Q'))) :=
    tendsto_of_sq (F := fun ρ : ℝ => fib (sg (e none)) {y | ptSq e y < ρ} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < ρ}) (tendsto_fibSq e he hf)
  have hd2 : Tendsto (fun ρ : ℝ => μ' {g | hsDist g < ρ} /
      (volume : Measure (EuclideanSpace ℝ (Fin ((P' + Q') ^ 2)))) {x | ‖x‖ ^ 2 < ρ})
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_sq (F := fun ρ : ℝ => μ' {g | hsDist g < ρ} /
      (volume : Measure (EuclideanSpace ℝ (Fin ((P' + Q') ^ 2)))) {x | ‖x‖ ^ 2 < ρ}) ?_
    refine (show Tendsto (fun r : ℝ => μ' {g | hsDist g < r ^ 2} / ballVol ((P' + Q') ^ 2) r)
      (𝓝[>] 0) (𝓝 1) from h').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← ballVol_eq _ hr]
  have hl2 : ∀ r : ℝ, 0 < r →
      (volume : Measure (EuclideanSpace ℝ (Fin ((P' + Q') ^ 2)))) {x | ‖x‖ ^ 2 < r} ≠ 0 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin ((P' + Q') ^ 2)))) {x | ‖x‖ ^ 2 < r} ≠ ⊤ := by
    intro r hr
    have hq := ballVol_eq ((P' + Q') ^ 2) (Real.sqrt_pos.2 hr)
    rw [Real.sq_sqrt hr.le] at hq
    rw [hq]
    exact ⟨ballVol_ne_zero _ (Real.sqrt_pos.2 hr), ballVol_ne_top _ _⟩
  have hGW : Tendsto (fun ρ : ℝ =>
      ((fib (sg (e none))).prod μ') {p | ptSq e p.1 + hsDist p.2 < ρ} /
      ((volume : Measure (ℝ × Sp P' Q')).prod
        (volume : Measure (EuclideanSpace ℝ (Fin ((P' + Q') ^ 2)))))
        {p | tanSq p.1 + ‖p.2‖ ^ 2 < ρ}) (𝓝[>] 0) (𝓝 ((2 : ℝ≥0∞) ^ (P' + Q') * 1)) :=
    GlobalTheory.SublevelDensity.tendsto_prod_density _ _ _ _ (fib (sg (e none))) volume μ' volume
      (ptSq e) tanSq hsDist (fun x => ‖x‖ ^ 2) _ _ (continuous_ptSq e).measurable
      continuous_tanSq.measurable continuous_hsDist.measurable (continuous_norm.pow 2).measurable
      (ptSq_nonneg e) tanSq_nonneg hsDist_nonneg (fun x => sq_nonneg _)
      (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) ENNReal.one_ne_top (fun r hr => tanBall_ne r hr)
      hl2 hd1 hd2
  have hk0 : (2 : ℝ≥0∞) ^ (P' + Q') ≠ 0 := pow_ne_zero _ two_ne_zero
  have hkt : (2 : ℝ≥0∞) ^ (P' + Q') ≠ ⊤ := ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hF : Tendsto (fun r : ℝ =>
      ((fib (sg (e none))).prod μ') {p | ptSq e p.1 + hsDist p.2 < r ^ 2} /
      ballVol ((P + Q) ^ 2) r) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ENNReal.Tendsto.mul_const (hGW.comp tendsto_sq_pos)
      (b := ((2 : ℝ≥0∞) ^ (P' + Q'))⁻¹) (Or.inr (ENNReal.inv_ne_top.2 hk0))
    rw [mul_one, ENNReal.mul_inv_cancel hk0 hkt] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [card_eq e, GlobalTheory.T.ballVol_succ_sq_eq_pow_mul_prod P' Q' r hr]
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)]
    ring
  have hA : ∀ t : ℝ, 1 < t → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((fib (sg (e none))).prod μ') {p | ptSq e p.1 + hsDist p.2 < (t⁻¹ * r) ^ 2} ≤
        ∫⁻ y, (∫⁻ g', {g : UpqT P Q | hsDist g < r ^ 2}.indicator 1 (σ y * j g') ∂μ')
          ∂(fib (sg (e none))) ∧
      ∫⁻ y, (∫⁻ g', {g : UpqT P Q | hsDist g < r ^ 2}.indicator 1 (σ y * j g') ∂μ')
          ∂(fib (sg (e none))) ≤
        ((fib (sg (e none))).prod μ') {p | ptSq e p.1 + hsDist p.2 < (t * r) ^ 2} := by
    intro t ht
    have htp : 0 < t := by linarith
    have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    have htip : 0 < t⁻¹ := inv_pos.2 htp
    have ht2 : 1 < t ^ 2 := by nlinarith
    have ht2p : 0 < t ^ 2 := pow_pos htp 2
    obtain ⟨δ, hδ0, hδ⟩ := GlobalTheory.T.ptSq_add_hsDist_comparable_hsDist_mul P Q P' Q' e j hj (t ^ 2) ht2
    have hm : 0 < min δ 1 / 2 := half_pos (lt_min hδ0 one_pos)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < min δ 1 / 2 := by
      have hc : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h
      exact hc.eventually (eventually_lt_nhds hm)
    filter_upwards [hev, self_mem_nhdsWithin] with r hr2 hr0
    have hr0' : (0 : ℝ) < r := hr0
    have hmin : min δ 1 ≤ δ := min_le_left _ _
    have hmin1 : min δ 1 ≤ 1 := min_le_right _ _
    have hrr : 0 ≤ r ^ 2 := sq_nonneg r
    have hup : ∀ y, qf y = sg (e none) → ∀ g', σ y * j g' ∈ {g : UpqT P Q | hsDist g < r ^ 2} →
        (y, g') ∈ {p : Sp P Q × UpqT P' Q' | ptSq e p.1 + hsDist p.2 < (t * r) ^ 2} := by
      intro y hy g' hg
      have hg' : hsDist (σ y * j g') < r ^ 2 := hg
      have hact : act (σ y * j g') (baseVec e) = y := by
        rw [GlobalTheory.RealPlaceCompare.act_mul, hjs, hσ.2 y hy]
      have hp := ptSq_act_le e (σ y * j g')
      rw [hact] at hp
      have hsm : ptSq e y < min δ 1 := by linarith
      obtain ⟨hn1, hn2⟩ := hσ2 y hy (ne1 y (by linarith))
      have hb := (hδ y (σ y) (by linarith) (hσ.2 y hy) hn1 hn2 g').1
      have h3 : t ^ 2 * hsDist (σ y * j g') < t ^ 2 * r ^ 2 := mul_lt_mul_of_pos_left hg' ht2p
      show ptSq e y + hsDist g' < (t * r) ^ 2
      rw [mul_pow]
      linarith
    have hlo : ∀ y, qf y = sg (e none) → ∀ g',
        (y, g') ∈ {p : Sp P Q × UpqT P' Q' | ptSq e p.1 + hsDist p.2 < (t⁻¹ * r) ^ 2} →
        σ y * j g' ∈ {g : UpqT P Q | hsDist g < r ^ 2} := by
      intro y hy g' hg
      have hg' : ptSq e y + hsDist g' < (t⁻¹ * r) ^ 2 := hg
      have htr1 : t⁻¹ * r ≤ r := by
        have := mul_lt_mul_of_pos_right hti hr0'
        linarith
      have htr : (t⁻¹ * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (mul_pos htip hr0').le htr1 2
      have hd := hsDist_nonneg g'
      have hsm : ptSq e y < min δ 1 := by linarith
      obtain ⟨hn1, hn2⟩ := hσ2 y hy (ne1 y (by linarith))
      have hb := (hδ y (σ y) (by linarith) (hσ.2 y hy) hn1 hn2 g').2
      have h3 : t ^ 2 * (ptSq e y + hsDist g') < t ^ 2 * (t⁻¹ * r) ^ 2 :=
        mul_lt_mul_of_pos_left hg' ht2p
      have h4 : t ^ 2 * (t⁻¹ * r) ^ 2 = r ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ htp.ne', one_pow, one_mul]
      show hsDist (σ y * j g') < r ^ 2
      linarith
    refine ⟨?_, ?_⟩
    · rw [Measure.prod_apply (hTm _)]
      refine lintegral_mono_ae ?_
      filter_upwards [GlobalTheory.RealPlaceCompare.ae_qf hf (sg (e none))] with y hy
      rw [← lintegral_indicator_one (measurable_prodMk_left (hTm _))]
      exact lintegral_mono fun g' => indicator_one_le_indicator_one_of_imp (hlo y hy g')
    · rw [Measure.prod_apply (hTm _)]
      refine lintegral_mono_ae ?_
      filter_upwards [GlobalTheory.RealPlaceCompare.ae_qf hf (sg (e none))] with y hy
      rw [← lintegral_indicator_one (measurable_prodMk_left (hTm _))]
      exact lintegral_mono fun g' => indicator_one_le_indicator_one_of_imp (hup y hy g')
  have hLV := GlobalTheory.CompactDualQuot.tendsto_div_of_squeeze
    (F := fun r : ℝ => ((fib (sg (e none))).prod μ') {p | ptSq e p.1 + hsDist p.2 < r ^ 2})
    (V := ballVol ((P + Q) ^ 2))
    (A := fun r : ℝ => ∫⁻ y, (∫⁻ g', {g : UpqT P Q | hsDist g < r ^ 2}.indicator 1
      (σ y * j g') ∂μ') ∂(fib (sg (e none))))
    ENNReal.one_ne_top (fun t r ht hr => ballVol_mul _ t r ht hr) hF hA
  have hκV : Tendsto (fun r : ℝ => (∫⁻ y, (∫⁻ g', {g : UpqT P Q | hsDist g < r ^ 2}.indicator 1
      (σ y * j g') ∂μ') ∂(fib (sg (e none)))) / ballVol ((P + Q) ^ 2) r) (𝓝[>] 0)
      (𝓝 ((κ : ℝ≥0∞) * 1)) := by
    refine (ENNReal.Tendsto.const_mul (show Tendsto (fun r : ℝ => μ {g | hsDist g < r ^ 2} /
      ballVol ((P + Q) ^ 2) r) (𝓝[>] 0) (𝓝 1) from h) (Or.inr ENNReal.coe_ne_top)).congr' ?_
    filter_upwards with r
    rw [hL r, mul_div_assoc]
  have := tendsto_nhds_unique hκV hLV
  rwa [mul_one] at this
end GlobalTheory.GaugeQuot
