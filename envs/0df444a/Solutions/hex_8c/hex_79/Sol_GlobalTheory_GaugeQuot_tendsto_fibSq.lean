-- Prove2me | solution 1 for GlobalTheory.GaugeQuot.tendsto_fibSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:00.591358+00:00
-- url     : https://prove2.me/submissions/e5f4c0e5-1215-47eb-9a48-0699f09c81be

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
import Theorems.hex_3f.hex_ae.Thm_GlobalTheory_GaugeQuot_tanBall_mul
import Theorems.hex_97.hex_91.Thm_GlobalTheory_GaugeQuot_tanBall_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_3b.hex_94.Thm_GlobalTheory_FibrePolar_fibre_eq_polar
import Theorems.hex_14.hex_22.Thm_GlobalTheory_GaugeQuot_continuous_ptSq
import Theorems.hex_e4.hex_21.Thm_GlobalTheory_T_polar_tanSq_ptSq_compare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
  GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.GaugeQuot
theorem _root_.solution (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (he : SignCompat e)
    {fib : ℝ → Measure (Sp P Q)} (hf : IsDxDq fib) :
    Tendsto (fun r : ℝ => fib (sg (e none)) {y | ptSq e y < r ^ 2} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2}) (𝓝[>] 0)
      (𝓝 ((2 : ℝ≥0∞) ^ (P' + Q'))) := by
  have hV0 : ∀ r : ℝ, 0 < r → (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2} ≠ 0 ∧
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2} ≠ ⊤ :=
    fun r hr => tanBall_ne (r ^ 2) (pow_pos hr 2)
  have hVV : Tendsto (fun r : ℝ => (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2}) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (ENNReal.div_self (hV0 r hr).1 (hV0 r hr).2).symm
  have hpi : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  have hAV : Tendsto (fun r : ℝ => (volume : Measure (ℝ × Sp P' Q'))
      {u | u.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ ptSq e (polarPt e u) < r ^ 2} /
      (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2}) (𝓝[>] 0) (𝓝 1) := by
    refine GlobalTheory.CompactDualQuot.tendsto_div_of_squeeze
      (F := fun r : ℝ => (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2})
      (V := fun r : ℝ => (volume : Measure (ℝ × Sp P' Q')) {x | tanSq x < r ^ 2})
      ENNReal.one_ne_top (fun t r ht hr => tanBall_mul t r ht hr) hVV ?_
    intro t ht
    have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    have htp : 0 < t⁻¹ := inv_pos.2 (by linarith)
    filter_upwards [GlobalTheory.T.polar_tanSq_ptSq_compare P Q P' Q' e t ht, hpi, self_mem_nhdsWithin] with r hr hr1 hr0
    have hr0' : (0 : ℝ) < r := hr0
    refine ⟨measure_mono fun u hu => ?_, measure_mono fun u hu => ?_⟩
    · have hu' : tanSq u < (t⁻¹ * r) ^ 2 := hu
      have hs : 0 ≤ ∑ i, ‖u.2 i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
      have h1 : u.1 ^ 2 < (t⁻¹ * r) ^ 2 := by unfold tanSq at hu'; linarith
      have h5 := mul_lt_mul_of_pos_right hti hr0'
      have hb : t⁻¹ * r < Real.pi := by linarith [Real.pi_gt_three]
      have habs := abs_lt_of_sq_lt_sq' h1 (mul_pos htp hr0').le
      have hmem : u.1 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [habs.1], by linarith [habs.2]⟩
      exact ⟨hmem, (hr u hmem).1 hu'⟩
    · obtain ⟨hmem, hpt⟩ := hu
      exact (hr u hmem).2 hpt
  have hfib : ∀ᶠ r in 𝓝[>] (0 : ℝ), fib (sg (e none)) {y | ptSq e y < r ^ 2} =
      (2 : ℝ≥0∞) ^ (P' + Q') * (volume : Measure (ℝ × Sp P' Q'))
        {u | u.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ ptSq e (polarPt e u) < r ^ 2} := by
    filter_upwards [hpi, self_mem_nhdsWithin] with r hr1 hr0
    have hr0' : (0 : ℝ) < r := hr0
    refine GlobalTheory.FibrePolar.fibre_eq_polar P Q P' Q' e he fib hf _
      (measurableSet_lt (continuous_ptSq e).measurable measurable_const) ?_
    intro y hy h0
    have hy' : ptSq e y < r ^ 2 := hy
    have hs : 0 ≤ ∑ i, ‖y (e (some i))‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    unfold ptSq at hy'
    rw [h0, zero_sub, norm_neg, norm_one] at hy'
    nlinarith
  have hlim := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ (P' + Q')) hAV (Or.inr (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hfib] with r hr
  rw [hr, mul_div_assoc]
end GlobalTheory.GaugeQuot
