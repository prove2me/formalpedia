-- Prove2me | solution 1 for GlobalTheory.CompactDualQuot.const_mul_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:39:07.981248+00:00
-- url     : https://prove2.me/submissions/7508e743-8985-4a4e-bba2-b06873a25171

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
import Definitions.hex_e7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasureStatement
import Definitions.hex_95.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinatesStatement
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentGStatement
import Definitions.hex_8d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVectorStatement
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadricStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Definitions.hex_60.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliserStatement
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_24.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizerStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTraStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlockStatement
import Definitions.hex_77.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProofStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCompactMatrixEntryAbsSumSublevel
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_CompactDualQuot_ballU_props
import Theorems.hex_3b.hex_ed.Thm_GlobalTheory_CompactDualQuot_tanBall_props
import Theorems.hex_8d.hex_4d.Thm_GlobalTheory_CompactDualQuot_tendsto_gauge
import Theorems.hex_fb.hex_eb.Thm_GlobalTheory_CompactDualQuot_tendsto_fib
import Theorems.hex_bc.hex_a1.Thm_GlobalTheory_CompactDualQuot_ptGauge_act_le
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_09.Thm_GlobalTheory_CompactDualQuot_continuous_gauge
import Theorems.hex_11.hex_70.Thm_GlobalTheory_CompactDualQuot_continuous_matrixEntryAbsSum
import Theorems.hex_9d.hex_36.Thm_GlobalTheory_CompactDualQuot_continuous_ptGauge
import Theorems.hex_ab.hex_6e.Thm_GlobalTheory_CompactDualQuot_continuous_tanGauge
import Theorems.hex_2e.hex_50.Thm_GlobalTheory_CompactDualQuot_ptGauge_nonneg
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_CompactDualQuot_tanGauge_nonneg
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_e7.hex_b4.Thm_GlobalTheory_CompactDualQuot_weightAbsEntrySum_nonneg
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_f1.hex_50.Thm_GlobalTheory_PerpFrameTranslate_act_mul
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_RealPlaceCompare_act_mul
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf
import Theorems.hex_be.hex_92.Thm_GlobalTheory_T_exists_tangent_borelSection_quadric
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_T_hermitianNormFibreMeasure_finite_invariant
import Theorems.hex_89.hex_98.Thm_GlobalTheory_T_quadricPointGauge_section_mul_block_compare
import Theorems.hex_ce.hex_b7.Thm_GlobalTheory_T_tendsto_sublevel_density_prod_measure
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_T_unitaryLie_volume_ball_split_basis_vector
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
open GlobalTheory GlobalTheory.CompactDualQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.CompactDualQuot
theorem _root_.solution (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (he : SignCompat e)
    {fib : ℝ → Measure (Sp P Q)} (hf : IsDxDq fib) (j : UpqT P' Q' →* UpqT P Q)
    (hj : IsBlockEmb e j) (hjc : Continuous j) (hjs : ∀ g, act (j g) (baseVec e) = baseVec e)
    {μ : Measure (UpqT P Q)} {μ' : Measure (UpqT P' Q')} [μ'.IsHaarMeasure]
    {a a' : ℝ≥0∞} (ha : a ≠ ⊤) (ha' : a' ≠ ⊤) (h : OmegaDensity μ a) (h' : OmegaDensity μ' a')
    (κ : ℝ≥0) (hκ : ∀ s : Sp P Q → UpqT P Q, IsSection (sg (e none)) (baseVec e) s →
      ∀ f : UpqT P Q → ℝ≥0∞, Measurable f →
        ∫⁻ y, (∫⁻ g', f (s y * j g') ∂μ') ∂(fib (sg (e none))) = κ * ∫⁻ g, f g ∂μ) :
    κ * a = a' := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  obtain ⟨i1', i2', i3', i4', i5', -⟩ := GlobalTheory.UpqTopology.upq_lcsc P' Q'
  haveI : BorelSpace (lieU P' Q') := ⟨rfl⟩
  obtain ⟨σ, hσ, hσe⟩ := GlobalTheory.T.exists_tangent_borelSection_quadric P Q P' Q' e
  have ⟨lam, hl, _⟩ := h
  have ⟨lam', hl', _⟩ := h'
  haveI := hl'.1
  haveI : LocallyCompactSpace (Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ) :=
    inferInstanceAs (LocallyCompactSpace ((Fin P' ⊕ Fin Q') → (Fin P' ⊕ Fin Q') → ℂ))
  haveI : SecondCountableTopology (Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ) :=
    inferInstanceAs (SecondCountableTopology ((Fin P' ⊕ Fin Q') → (Fin P' ⊕ Fin Q') → ℂ))
  haveI : LocallyCompactSpace (lieU P' Q') :=
    (Submodule.closed_of_finiteDimensional (lieU P' Q')).isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (lieU P' Q') :=
    TopologicalSpace.Subtype.secondCountableTopology _
  set ν := fib (sg (e none)) with hν
  haveI : IsFiniteMeasureOnCompacts ν := (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant P Q fib _ hf (sg_ne_zero _)).1
  haveI : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have h1 := GlobalTheory.T.tendsto_sublevel_density_prod_measure _ _ _ _ ν volume μ' lam' (ptGauge e) tanGauge gauge
    (fun X => l1 (X : Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ)) _ a'
    (continuous_ptGauge e).measurable continuous_tanGauge.measurable continuous_gauge.measurable
    (continuous_matrixEntryAbsSum.comp continuous_subtype_val).measurable (ptGauge_nonneg e) tanGauge_nonneg
    (fun _ => weightAbsEntrySum_nonneg _) (fun _ => weightAbsEntrySum_nonneg _) (by simp) ha' tanBall_props.2
    (ballU_props hl').2 (tendsto_fib e he hf) (tendsto_gauge ha' h' hl')
  have h20 : (2 : ℝ≥0∞) ^ (P' + Q') ≠ 0 := by simp
  have h2t : (2 : ℝ≥0∞) ^ (P' + Q') ≠ ⊤ := by simp
  have h2 : Tendsto (fun r : ℝ => (ν.prod μ') {p | ptGauge e p.1 + gauge p.2 < r} /
      lam (ballU P Q r)) (𝓝[>] 0) (𝓝 a') := by
    have h3 := ENNReal.Tendsto.const_mul (a := ((2 : ℝ≥0∞) ^ (P' + Q'))⁻¹) h1
      (Or.inr (ENNReal.inv_ne_top.2 h20))
    rw [← mul_assoc, ENNReal.inv_mul_cancel h20 h2t, one_mul] at h3
    refine h3.congr fun r => ?_
    rw [GlobalTheory.T.unitaryLie_volume_ball_split_basis_vector P Q P' Q' e he lam lam' hl hl' r, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl h20) (Or.inl h2t)]
    ring
  have hm : Measurable fun p : Sp P Q × UpqT P' Q' => σ p.1 * j p.2 :=
    (hσ.1.comp measurable_fst).mul (hjc.measurable.comp measurable_snd)
  have hS : ∀ r : ℝ, MeasurableSet {g : UpqT P Q | gauge g < r} := fun r =>
    (isOpen_lt continuous_gauge continuous_const).measurableSet
  have h4 : ∀ r : ℝ, (ν.prod μ') {p | gauge (σ p.1 * j p.2) < r} = κ * μ {g | gauge g < r} := by
    intro r
    rw [← lintegral_indicator_one (hS r), ← hκ σ hσ _ (measurable_one.indicator (hS r)),
      ← lintegral_indicator_one (s := {p : Sp P Q × UpqT P' Q' | gauge (σ p.1 * j p.2) < r})
        (hm (hS r))]
    exact lintegral_prod _ (measurable_one.indicator (hm (hS r))).aemeasurable
  have hae : ∀ᵐ p ∂(ν.prod μ'), qf p.1 = sg (e none) :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ')).ae (GlobalTheory.RealPlaceCompare.ae_qf hf _)
  have h5 : Tendsto (fun r : ℝ => (ν.prod μ') {p | gauge (σ p.1 * j p.2) < r} /
      lam (ballU P Q r)) (𝓝[>] 0) (𝓝 a') := by
    refine tendsto_div_of_squeeze ha' (ballU_props hl).1 h2 fun t ht => ?_
    obtain ⟨δ, hδ, H⟩ := GlobalTheory.T.quadricPointGauge_section_mul_block_compare P Q P' Q' e j hj t ht
    have ht0 : 0 < t := by linarith
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min δ 1 / 2 by positivity)] with r hr
    have hr1 : 2 * r < δ := by linarith [hr.2, min_le_left δ 1]
    have hr2 : 2 * r < 1 := by linarith [hr.2, min_le_right δ 1]
    have key : ∀ p : Sp P Q × UpqT P' Q', qf p.1 = sg (e none) → ptGauge e p.1 < 2 * r →
        ptGauge e p.1 + gauge p.2 ≤ t * gauge (σ p.1 * j p.2) ∧
          gauge (σ p.1 * j p.2) ≤ t * (ptGauge e p.1 + gauge p.2) := fun p hp hlt => by
      have hne : p.1 (e none) ≠ -1 := fun h0 => by
        have h6 : ‖p.1 (e none) - 1‖ + 2 * ∑ i, ‖p.1 (e (some i))‖ < 2 * r := hlt
        have h7 : 0 ≤ ∑ i, ‖p.1 (e (some i))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h8 : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
        rw [h0, h8] at h6
        linarith
      exact H p.1 (σ p.1) (by linarith) (hσ.2 _ hp) (hσe _ hp hne).1 (hσe _ hp hne).2 p.2
    refine ⟨measure_mono_ae (hae.mono fun p hp hlt => ?_),
      measure_mono_ae (hae.mono fun p hp hlt => ?_)⟩
    · have hlt : ptGauge e p.1 + gauge p.2 < t⁻¹ * r := hlt
      have h6 : t⁻¹ * r ≤ r := mul_le_of_le_one_left hr.1.le (inv_le_one_of_one_le₀ ht.le)
      have h7 : 0 ≤ gauge p.2 := weightAbsEntrySum_nonneg _
      have h8 := (key p hp (by linarith [hr.1])).2
      exact h8.trans_lt ((lt_inv_mul_iff₀ ht0).1 hlt)
    · have hlt : gauge (σ p.1 * j p.2) < r := hlt
      have h6 := ptGauge_act_le e (σ p.1 * j p.2)
      rw [GlobalTheory.RealPlaceCompare.act_mul, hjs, hσ.2 _ hp] at h6
      exact (key p hp (by linarith)).1.trans_lt (mul_lt_mul_of_pos_left hlt ht0)
  have h6 := ENNReal.Tendsto.const_mul (a := (κ : ℝ≥0∞)) (tendsto_gauge ha h hl)
    (Or.inr ENNReal.coe_ne_top)
  refine tendsto_nhds_unique (h6.congr fun r => ?_) h5
  rw [h4, mul_div_assoc]
end GlobalTheory.CompactDualQuot
